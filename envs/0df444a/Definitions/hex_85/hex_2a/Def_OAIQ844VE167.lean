-- Prove2me | Definitions.hex_85.hex_2a.Def_OAIQ844VE167
-- name    : OAIQ844VE167
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:05:34.339555+00:00
-- url     : https://prove2.me/theorems/852a7291-ce58-5400-97dd-79c572156652
-- title:
--   Definitions bundle OAIQ844VE167 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 235 declarations of OpenAI's Lean: 230 definitions, 1 instance and 4 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1010`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1025`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1027`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1035`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1038`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1041`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1044`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1070`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1074`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1097`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1205`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1237`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1239`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1252`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1255`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1256`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1260`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1268`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1277`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1280` and 190 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_ManySortedModel_FieldHomomorphism`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/FieldHomomorphism.lean), [`EffectiveVojta_ManySortedModel_QuotationTransfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/QuotationTransfer.lean), [`Transcendence_Geo_Cx_Tower`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Cx/Tower.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE142`, `OAIQ844VE144`, `OAIQ844VE147` and `OAIQ844VE162` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE184`, `OAIQ844VE185`, `OAIQ844VE187` and `OAIQ844VE188`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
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
import Mathlib.Algebra.Ring.NegOnePow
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_77.hex_bb.Def_OAIQ844VE142
import Definitions.hex_82.hex_05.Def_OAIQ844VE144
import Definitions.hex_6e.hex_93.Def_OAIQ844VE147
import Definitions.hex_e0.hex_97.Def_OAIQ844VE162

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec1702_3440_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889804) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46724) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17460) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1259078144) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_41

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_138

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_145

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_76

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_201

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec1702_3440_1_229

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_235

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_353

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_557 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec1702_3440_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec1702_3440_1_371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec1702_3440_1_105 ec1702_3440_1_165 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_586 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec1702_3440_1_312 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_589 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_332

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_595 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) ec1702_3440_1_353 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_353) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889848) ec1702_3440_1_353

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_599 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_379 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_613 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec1702_3440_1_345 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec1702_3440_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_679 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 296688))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_680 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213704) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213704) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213704))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_681 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 205424))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_682 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 182435421196911966792187904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 182435421196911966792187904) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 182435421196911966792187904) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 182435421196911966792187904))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45952334281423979616760978472960))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_686 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44752))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_688 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_705 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec1702_3440_1_589 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec1702_3440_1_589

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_709 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_714 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573833472))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_720 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  ec1702_3440_1_160 ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_724 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_726 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 565444736))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_728 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42628) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42628))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_732 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8756))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_738 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_740 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13584))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_749 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1295104))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_750 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58429456))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_756 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13784) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13784))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_759 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) ec1702_3440_1_537 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9889848) ec1702_3440_1_537

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec1702_3440_1_130 ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_766 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29033985212416))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_768 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16692) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16692))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_774 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889804) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889804) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9889804))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_778 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46724) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46724))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_783 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 175376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 175376) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 175376))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_787 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_90) :=
  ec1702_3440_1_190 ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17460) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17460) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17460))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_795 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_797 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13968))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_800 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec1702_3440_1_105 ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_804 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2066035336255469786904))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_807 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8884))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_809 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10476) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10476))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_811 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22632))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_812 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_105 (ec1702_3440_1_295 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_813 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1259078144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1259078144) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1259078144) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1259078144))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_829 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_833 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10732) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10732))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_834 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 178512))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_838 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16820) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16820))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_844 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412932) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412932) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412932) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412932))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_848 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 516508834063867446040))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_851 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55902212))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_852 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889848) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9889848))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_862 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213696) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213696) (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213696))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_878 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec1702_3440_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_200 (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_882 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec1702_3440_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_101) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_273 (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1010 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_646 I A C (ec1702_3440_1_60 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1023 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_435 I A C ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1025 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.j I A C ec_h0 ec_h1 (ec1702_3440_1_181 I A u) (ec1702_3440_1_177 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1027 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_134 (ec1702_3440_1_736 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1035 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_115 (ec1702_3440_1_840 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1038 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1041 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_362 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1044 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (i : I) ↦ Real.log (ec1702_3440_1_115 (ec1702_3440_1_445 I A C u i))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1070 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ Real.log (ec1702_3440_1_115 (ec1702_3440_1_755 I A ec_h0 ec_h1 ec_h2 C u))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1074 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ Real.log (ec1702_3440_1_115 (ec1702_3440_1_776 I A ec_h0 ec_h1 ec_h2 C u))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1097 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (@OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (ec1702_3440_1_181 I A u) (ec1702_3440_1_173 I A u) c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1107 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_820 (ec1702_3440_1_184 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1108 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1038 I A C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1129 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_316 (ec1702_3440_1_427 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1139 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ Real.log (ec1702_3440_1_1035 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec1702_3440_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  ec1702_3440_1_323 ec1702_3440_1_466

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1144 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_435 I A C ec1702_3440_1_466

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1146 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ Real.log (ec1702_3440_1_1129 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1156 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_313 (ec1702_3440_1_172 I A C) ec1702_3440_1_221

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1159 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_316 (ec1702_3440_1_610 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1160 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1108 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1164 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ Real.log (ec1702_3440_1_1159 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1165 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1108 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1176 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec1702_3440_1_1108 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1182 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_101) :=
  fun (n : Real) ↦ ec1702_3440_1_273 n ec1702_3440_1_765

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1187 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec1702_3440_1_158) :=
  fun (n : Real) ↦ ec1702_3440_1_204 n ec1702_3440_1_688

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1190 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (n : Real) ↦ ec1702_3440_1_200 n ec1702_3440_1_800

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1205 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_582 (ec1702_3440_1_362 I A C) n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1208 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec1702_3440_1_43) :=
  fun (n : Real) ↦ ec1702_3440_1_238 n ec1702_3440_1_738

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  ec1702_3440_1_200 ec1702_3440_1_167 ec1702_3440_1_581

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  ec1702_3440_1_200 ec1702_3440_1_182 ec1702_3440_1_581

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1252 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_76) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) ec1702_3440_1_76 ec1702_3440_1_306 (ec1702_3440_1_433 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1255 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_872 (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1256 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_90) :=
  fun (n : Real) ↦ ec1702_3440_1_190 (ec1702_3440_1_60 n) ec1702_3440_1_720

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1260 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) ec1702_3440_1_58) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13784) ec1702_3440_1_58 (ec1702_3440_1_60 n) ec1702_3440_1_756

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1268 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_134 (ec1702_3440_1_1156 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1277 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_90) :=
  fun (n : Real) ↦ ec1702_3440_1_787 (ec1702_3440_1_455 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1280 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec1702_3440_1_1165 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_145) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_145 ec1702_3440_1_165 ec1702_3440_1_679

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1288 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_331 I A C) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_138) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_138 ec1702_3440_1_165 ec1702_3440_1_851

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1290 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Prop :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_18 (ec1702_3440_1_1205 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_41 ec1702_3440_1_165 ec1702_3440_1_681

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1292 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1038 I A C ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_90) :=
  ec1702_3440_1_190 ec1702_3440_1_165 ec1702_3440_1_720

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec1702_3440_1_74) :=
  ec1702_3440_1_196 ec1702_3440_1_182 ec1702_3440_1_795

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_103) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec1702_3440_1_103 ec1702_3440_1_165 ec1702_3440_1_829

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1316 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_1027 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1319 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) (nat_lit 1)) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) (nat_lit 1) (ec1702_3440_1_1147 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 113424))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1320 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1268 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1329 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec1702_3440_1_172 I A C) ec1702_3440_1_212

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1330 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_316 (ec1702_3440_1_1025 I A ec_h0 ec_h1 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1348 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_903 (ec1702_3440_1_610 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1350 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_1107 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1352 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec1702_3440_1_185 (@instHMul.{0} Real (@MulOne.toMul.{0} Real (@MulOneClass.toMulOne.{0} Real (@Monoid.toMulOneClass.{0} Real (@DivInvMonoid.toMonoid.{0} Real Real.instDivInvMonoid))))) (ec1702_3440_1_362 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1354 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1288 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1355 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_200 (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_800

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1358 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ Real.log (ec1702_3440_1_1330 I A ec_h0 ec_h1 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1370 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_386 (ec1702_3440_1_1156 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1380 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_878 I A C ec1702_3440_1_800

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1388 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_101) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_882 I A C ec1702_3440_1_765

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1392 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec1702_3440_1_78) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec1702_3440_1_78 (ec1702_3440_1_331 I A C) ec1702_3440_1_859

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1397 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1160 I A C n (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1400 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1153 (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1412 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1255 I A C ec1702_3440_1_212

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) ec1702_3440_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16692) ec1702_3440_1_8 ec1702_3440_1_493 ec1702_3440_1_768

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1414 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (i : I) ↦ ec1702_3440_1_582 (Real.log (ec1702_3440_1_115 (ec1702_3440_1_445 I A C u i))) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1415 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_105 (ec1702_3440_1_1268 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46724) ec1702_3440_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46724) ec1702_3440_1_9 ec1702_3440_1_493 ec1702_3440_1_778

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1419 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_361 (ec1702_3440_1_427 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_610 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1420 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1255 I A C ec1702_3440_1_198

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) ec1702_3440_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10732) ec1702_3440_1_86 ec1702_3440_1_493 ec1702_3440_1_833

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) ec1702_3440_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16820) ec1702_3440_1_50 ec1702_3440_1_493 ec1702_3440_1_838

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) ec1702_3440_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10476) ec1702_3440_1_29 ec1702_3440_1_493 ec1702_3440_1_809

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1427 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_130 (ec1702_3440_1_1268 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1429 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_134 (ec1702_3440_1_1329 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1430 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17460) ec1702_3440_1_124) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17460) ec1702_3440_1_124 ec1702_3440_1_493 ec1702_3440_1_791

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1431 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_582 (ec1702_3440_1_1139 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1433 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1170 (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1437 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_582 (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1440 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Prop :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_1420 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1453 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec1702_3440_1_149) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec1702_3440_1_149 (ec1702_3440_1_502 I A C) ec1702_3440_1_709

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1473 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_582 (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1483 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec1702_3440_1_133) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) ec1702_3440_1_133 (ec1702_3440_1_502 I A C) ec1702_3440_1_749

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1488 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1431 I A ec_h0 ec_h1 ec_h2 C u H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1491 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  ec1702_3440_1_11 ec1702_3440_1_1342 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1494 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1495 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1420 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1499 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  ec1702_3440_1_160 ec1702_3440_1_1332 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1502 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ ec1702_3440_1_582 (Real.log (ec1702_3440_1_115 (ec1702_3440_1_494 I A ec_h0 ec_h1 ec_h2 C u i))) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1506 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_1268 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1507 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1510 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_1288 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1526 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_131 (ec1702_3440_1_1420 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1536 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Prop :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @Eq.{1} Real (ec1702_3440_1_1488 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1564 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1494 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1568 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec1702_3440_1_1495 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1574 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec1702_3440_1_1494 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1577 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ Real.log (ec1702_3440_1_115 (ec1702_3440_1_1419 I A ec_h0 ec_h1 ec_h2 C u))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1579 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec1702_3440_1_1495 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1582 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1344 n (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_259 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_259) :=
  ec1702_3440_1_328 ec1702_3440_1_1332

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1588 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  ec1702_3440_1_323 ec1702_3440_1_182 ec1702_3440_1_1237

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1593 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1526 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1604 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1103 I ec_h0 (ec1702_3440_1_1044 I A C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1608 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_36 I A)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1612 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec1702_3440_1_1526 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1622 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  ec1702_3440_1_323 ec1702_3440_1_167 ec1702_3440_1_1239

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1636 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_361 (ec1702_3440_1_1025 I A ec_h0 ec_h1 C u) (ec1702_3440_1_610 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1638 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_280) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) ec1702_3440_1_280 ec1702_3440_1_165 (ec1702_3440_1_1252 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1651 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_2) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_2 (ec1702_3440_1_1037 n) ec1702_3440_1_848

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1653 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec1702_3440_1_43) :=
  fun (n : Real) ↦ ec1702_3440_1_238 (ec1702_3440_1_1037 n) ec1702_3440_1_738

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_245) :=
  ec1702_3440_1_407 ec1702_3440_1_182 ec1702_3440_1_1301

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1663 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889804) ec1702_3440_1_5) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889804) ec1702_3440_1_5 (ec1702_3440_1_1108 I A C n) ec1702_3440_1_774

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1666 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_202) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_202 ec1702_3440_1_182 ec1702_3440_1_1291

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1667 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec1702_3440_1_1593 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1672 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1686 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1259078144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1259078144) ec1702_3440_1_127) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1259078144) ec1702_3440_1_127 (ec1702_3440_1_1108 I A C n) ec1702_3440_1_813

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1687 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_257) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_257 ec1702_3440_1_182 ec1702_3440_1_1289

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1688 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_357 I ec_h0 (ec1702_3440_1_1414 I A C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1698 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1699 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_245) :=
  ec1702_3440_1_407 ec1702_3440_1_167 ec1702_3440_1_1301

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1702 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_260) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_260 ec1702_3440_1_182 ec1702_3440_1_1286

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1708 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_1437 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1709 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1163 (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1712 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_59) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_59 ec1702_3440_1_306 (ec1702_3440_1_1319 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1713 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_451 n (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1719 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_358 (ec1702_3440_1_1473 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1730 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_292 n) (ec1702_3440_1_1494 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1739 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec1702_3440_1_1352 I A C (ec1702_3440_1_700 n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1743 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_646 I A C ec1702_3440_1_1401

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1757 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1510 I A C ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1767 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_582 (ec1702_3440_1_1429 I A C) n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1772 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_72) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_72 (ec1702_3440_1_1234 n) ec1702_3440_1_684

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1775 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec1702_3440_1_153) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) ec1702_3440_1_153 (ec1702_3440_1_1234 n) ec1702_3440_1_714

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1779 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec1702_3440_1_158) :=
  ec1702_3440_1_204 ec1702_3440_1_1247 ec1702_3440_1_688

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1790 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_105 (ec1702_3440_1_1628 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1799 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_798 n (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1822 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1698 I A C (ec1702_3440_1_166 n)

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

@[simp] lemma pull_neg (a) : f.pull (-a) = -f.pull a := by
  ext; simp

end

end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_QuotationTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotation commutes with data constructors

`ValidCode` constructs an event for each type built from naturals, integers,
Booleans, products and lists. The event gives compatibility with quotation
uniformly over valid codes. The proof uses Mathlib's encodings and transfer
of the pairing function at standard arguments.
-/

section
noncomputable section

open Encodable

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable {C : Type u} (α β : Type) [Primcodable α] [Primcodable β]
  [Nonempty α] [Nonempty β] [Named α] [Named β]

/-! ## Validity and matching -/

/-! ## Base cases -/

/-! ## Products and lists -/

variable [ValidCode C α] [ValidCode C β]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def quoteMatch_prod : Event fun M : ManySortedModel C =>
    ∀ (x : α) (y : β), M.QuoteMatch (x, y) (M.pair (M.quote x) (M.quote y)) := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3)
    (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.prod α β ec_h0 ec_h1))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) (@Primcodable.toEncodable
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))))))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α) (y : β), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuoteMatch C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@Prod.mk α β x y) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.prod α β ec_h0 ec_h1))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))))))) fun (x : C) ↦ @Encodable.encode_prod_val α β (@Primcodable.toEncodable α ec_h0) (@Primcodable.toEncodable β ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : β), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) x))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.prod α β ec_h0 ec_h1))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 386767332011054140219595653)
    (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))
    (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α) (y : β), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuoteMatch C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@Prod.mk α β x y) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.code_quote C β ec_h1 ec_h3 ec_h5 ec_h7) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : β), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) x))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3)
    (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.prod α β ec_h0 ec_h1))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α) (y : β), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuoteMatch C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)
    (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@Prod.mk α β x y) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.code_quote C α ec_h0 ec_h2 ec_h4 ec_h6) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x y : Nat), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (Nat.pair x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))
    (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : β), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) x))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.prod α β ec_h0 ec_h1))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 386767332011054140219595653)
    (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))
    (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α) (y : β), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuoteMatch C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@Prod.mk α β x y) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw_pair C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : Prod α β) (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5))), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)) x)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuoteMatch C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M x a) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x y : Nat), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (Nat.pair x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))
    (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : β), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) x))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.prod α β ec_h0 ec_h1))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 386767332011054140219595653)
    (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))
    (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α) (y : β), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuoteMatch C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@Prod.mk α β x y) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quoteMatch_of_code C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : Prod α β) (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5))), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)) x)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuoteMatch C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M x a) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x y : Nat), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (Nat.pair x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : β), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) x))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.prod α β ec_h0 ec_h1))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : α) (y : β), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuoteMatch C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@Prod.mk α β x y) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (ticket : ∀ (x : Prod α β) (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C
    (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5))), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)) x)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuoteMatch C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M x a) (ticket_1 : ∀ (x y : Nat), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (Nat.pair x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M y))) (ticket_2 : ∀ (x : α), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (ticket_3 : ∀ (x : β), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) x))) (ticket_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C (Prod α β) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5)) x) (@Primcodable.prod α β ec_h0 ec_h1))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.prod C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))
    (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) x) ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))) fun (x : C) ↦ @Encodable.encode (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) (@Primcodable.toEncodable (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) x) ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)))))))) M) (x : α) (y : β) ↦ ticket (@Prod.mk α β x y) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y)) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode
    (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)) (@Prod.mk α β x y)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (Nat.pair (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y)))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)) (@Prod.mk α β x y)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (Nat.pair (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y))))) (@congrArg Nat Prop (@Encodable.encode (Prod α β) (@Encodable.Prod.encodable α β (@Primcodable.toEncodable α ec_h0) (@Primcodable.toEncodable β ec_h1)) (@Prod.mk α β x y)) (Nat.pair (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)) (fun (_a : Nat) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3)
    (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M _a)) (@Encodable.encode_prod_val α β (@Primcodable.toEncodable α ec_h0) (@Primcodable.toEncodable β ec_h1) x y))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (Nat.pair (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C
    (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M
    (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (Nat.pair (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y)))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (Nat.pair (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y))) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) _a)
    (ticket_1 (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782)
    (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C
    (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@Eq.symm (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) x)) (ticket_2 x)))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β
    (@Primcodable.toEncodable β ec_h1) y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1) (@instNonemptyProd α β ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd α β ec_h4 ec_h5) M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C α ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote C β ec_h3 ec_h5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 488038657559679326673393782) (instOfNatNat (nat_lit 488038657559679326673393782)))) fun (x : C) ↦ Nat.pair) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C α ec_h0 ec_h2 ec_h4 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x))) _a)) (@Eq.symm (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.codeNat C β ec_h1 ec_h3 ec_h5 M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw C M (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) y)) (ticket_3 y)))) (ticket_4 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C α ec_h0 ec_h2 ec_h4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C β ec_h1 ec_h3 ec_h5 M y)))))))))))))

instance instValidCodeProd : ValidCode C (α × β) where
  code_quote := (quoteMatch_prod α β).mono fun _ h p => (h p.1 p.2).code

def quote_prod : Event fun M : ManySortedModel C =>
    ∀ (x : α) (y : β), M.quote (x, y) = M.pair (M.quote x) (M.quote y) :=
  (quoteMatch_prod α β).mono fun _ h x y => (h x y).eq

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal towers and product totalization

`Tower X`: horizontal differential on `X : ℕ → Cx`.
`T.tot`: product total with differential `d_horiz + sign p * d_vert`.
* `X p`, `T.d p`: columns and horizontal differential
* `Tower.eval p`: component at p (vertical degree i-p)
* `Tower.Hom.tot` functoriality; scalar with `[∀ p, (X p).Scalar R] [T.IsLinear R]`
* `T.π` edge projection, `T.aug` from augmentation of row

See `TowerExact` for vanishing, edge sequences, quasi-isomorphisms.
-/

section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

namespace Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : Tower X} {U : Tower Y} {V : Tower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

/-! ## Total -/

/-! ## Mapping -/

/-! ## Edge -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma π_f_apply (x : T.tot.E i) :
    T.π.f i x = (X 0).reindex (by 
                                    exact (by rename_i ec_h0 ec_h1; exact (@id (@Eq Int (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) i) (@Decidable.byContradiction (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) (Int.instDecidableEq (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) fun (a : Not (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i)) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) (@LT.lt Int Int.instLTInt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) False (@Int.lt_or_gt_of_ne (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk
    (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) Int.instLEInt (@Int.sub_nonneg_of_le i (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int)))
    (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))))))) fun (h₂ : @LT.lt Int Int.instLTInt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i
    (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))
    (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))))))))))) (eval 0 x) := rfl

@[simp] lemma π_tot (f : T.Hom U) : U.π.comp f.tot = (f.app 0).comp T.π := by ext; simp

@[simp] lemma linear_π [∀ p, (X p).Scalar R] [T.IsLinear R] : T.π.Linear R := by intro i r x; simp

/-! ## Fiber -/

end Tower
end OAI.NumberTheory.Transcendence.Cx
end
end
end


