-- Prove2me | Definitions.hex_6e.hex_93.Def_OAIQ844VE147
-- name    : OAIQ844VE147
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:53:32.525435+00:00
-- url     : https://prove2.me/theorems/6e936158-3e3e-5a69-a7e2-3301e09c1205
-- title:
--   Definitions bundle OAIQ844VE147 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 394 declarations of OpenAI's Lean: 361 definitions, 1 inductive type or structure, 2 instances and 30 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_3856`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_11`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_196`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_210`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_215`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_229`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_239`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_245`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_249`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_259`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_266`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_270`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_273`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_278`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_323`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_324`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_328`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_331` and 322 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`EffectiveVojta_Jacobian_TargetLabel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetLabel.lean), [`EffectiveVojta_ManySortedModel_ValuationSubrings`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/ValuationSubrings.lean), [`EffectiveVojta_Transfer_NumberFieldJacobian`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/NumberFieldJacobian.lean), [`Transcendence_Eff_AlgHom`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/AlgHom.lean), [`Transcendence_Eff_VectorMap`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/VectorMap.lean), [`Transcendence_Tensor_Diagonal_HostVerify`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostVerify.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE125`, `OAIQ844VE127`, `OAIQ844VE128` and `OAIQ844VE129` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE167`, `OAIQ844VE169`, `OAIQ844VE170` and `OAIQ844VE171`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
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
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Fin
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
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_11.hex_25.Def_OAIQ844VE125
import Definitions.hex_c5.hex_dc.Def_OAIQ844VE127
import Definitions.hex_b5.hex_23.Def_OAIQ844VE128
import Definitions.hex_2e.hex_84.Def_OAIQ844VE129

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

variable {C}

namespace Bounds

local notation "M" => (C.m : ℝ)

variable (h : C.Bounds n r) {x : I → ℤ}
include h

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3503 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 2815)) ec70991_6921_1_1895) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1895 Bool.false (nat_lit 2815) (ec70991_6921_1_3494 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3518 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1909 ec70991_6921_1_2285) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_1909 ec70991_6921_1_2285 Bool.false Bool.false (ec70991_6921_1_3503 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3650 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1909 ec70991_6921_1_2285) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3518 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3612 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3681 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2243 ec70991_6921_1_2377) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3636 r n I ec_h0 A C (ec70991_6921_1_3650 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3682 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2521 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2446 ec70991_6921_1_2521) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2446 ec70991_6921_1_2521 Bool.false Bool.false (ec70991_6921_1_3681 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3706 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_944 r I A C) (ec70991_6921_1_167 I ec_h0 A C u) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_6921_1_944 r I A C) (ec70991_6921_1_944 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (ec70991_6921_1_242 I ec_h0 A ec_h1 C ec_h2 u) (ec70991_6921_1_167 I ec_h0 A C u)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ @ec70991_6921_1_1557 r I ec_h0 A ec_h1 C ec_h2 u (ec70991_6921_1_167 I ec_h0 A C u) (ec70991_6921_1_3705 r n I ec_h0 A ec_h1 C h ec_h2 u hx ht)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3751 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_1546 r I A C) (ec70991_6921_1_934 r I A C) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_595 I ec_h0 A ec_h1 C ec_h2 u (ec70991_6921_1_267 I ec_h0 A C u)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ @ec70991_6921_1_1793 r I A C (ec70991_6921_1_595 I ec_h0 A ec_h1 C ec_h2 u (ec70991_6921_1_267 I ec_h0 A C u)) (ec70991_6921_1_3750 r n I ec_h0 A ec_h1 C h ec_h2 u hx ht)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3752 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_595 I ec_h0 A ec_h1 C ec_h2 u (ec70991_6921_1_267 I ec_h0 A C u)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ ec70991_6921_1_3751 r n I ec_h0 A ec_h1 C h ec_h2 u hx ht (ec70991_6921_1_3671 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3753 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → ∀ {b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A}, @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) (ec70991_6921_1_9 I A) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_237 I ec_h0 A ec_h1 C ec_h2 u b) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ @ec70991_6921_1_101 I A (ec70991_6921_1_9 I A) (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_237 I ec_h0 A ec_h1 C ec_h2 u i)) (ec70991_6921_1_3752 r n I ec_h0 A ec_h1 C h ec_h2 u hx ht)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3823 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → Not (@LE.le.{0} Real Real.instLE (ec70991_6921_1_2063 r I ec_h0 A C) (ec70991_6921_1_944 r I A C)) → False :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec70991_6921_1_2063 r I ec_h0 A C) (ec70991_6921_1_944 r I A C))) ↦ ec70991_6921_1_3801 r n I ec_h0 A ec_h1 C h fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec70991_6921_1_3806 r I ec_h0 A C) (ec70991_6921_1_3803 r I A C)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 161840) ec70991_6921_1_1183 (ec70991_6921_1_2519 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2524 ec70991_6921_1_2571) (ec70991_6921_1_3709 r n I ec_h0 A C (ec70991_6921_1_3682 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3649 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3535 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3526 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_2031 Bool.false (nat_lit 255) (ec70991_6921_1_3169 r n I ec_h0 A C (ec70991_6921_1_2693 r n I ec_h0 A ec_h1 C h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) (Nat.add ec70991_6921_1_1690 ec70991_6921_1_1549) (ec70991_6921_1_3820 r I ec_h0 A C) (ec70991_6921_1_3814 r I A C) ec70991_6921_1_677 (ec70991_6921_1_487 ec70991_6921_1_344) (ec70991_6921_1_2578 r I ec_h0 A C) (ec70991_6921_1_3821 r I ec_h0 A C ec70991_6921_1_344 (ec70991_6921_1_3814 r I A C) (ec70991_6921_1_2367 r I ec_h0 A C) (ec70991_6921_1_2391 r I ec_h0 A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec70991_6921_1_3819 r I ec_h0 A C ec70991_6921_1_1690 ec70991_6921_1_1549 Bool.true Bool.true (ec70991_6921_1_3819 r I ec_h0 A C ec70991_6921_1_955 ec70991_6921_1_1308 Bool.true Bool.false (ec70991_6921_1_3815 r I ec_h0 A C (ec70991_6921_1_3813 r I A C) (ec70991_6921_1_3822 r I ec_h0 A C) ec70991_6921_1_569 ec70991_6921_1_640 (ec70991_6921_1_3821 r I ec_h0 A C ec70991_6921_1_55 (ec70991_6921_1_3813 r I A C) (ec70991_6921_1_3817 r I ec_h0 A C) (ec70991_6921_1_3816 r I ec_h0 A C)) (ec70991_6921_1_3818 r I ec_h0 A C ec70991_6921_1_147 (ec70991_6921_1_3822 r I ec_h0 A C) (ec70991_6921_1_2022 r I ec_h0 A C) (ec70991_6921_1_2577 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70991_6921_1_3822 r I ec_h0 A C) (ec70991_6921_1_3813 r I A C) h_1)) (ec70991_6921_1_2737 r I ec_h0 A C)) (ec70991_6921_1_2743 r I ec_h0 A C (ec70991_6921_1_3815 r I ec_h0 A C (ec70991_6921_1_3806 r I ec_h0 A C) (ec70991_6921_1_3813 r I A C) ec70991_6921_1_726 ec70991_6921_1_585 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_2392 r I ec_h0 A C) (ec70991_6921_1_3820 r I ec_h0 A C) ec70991_6921_1_661 (nat_lit 2) (ec70991_6921_1_3821 r I ec_h0 A C ec70991_6921_1_202 (ec70991_6921_1_3820 r I ec_h0 A C) (ec70991_6921_1_2260 r I ec_h0 A C) (ec70991_6921_1_2558 r I ec_h0 A C))) (ec70991_6921_1_3818 r I ec_h0 A C ec70991_6921_1_55 (ec70991_6921_1_3813 r I A C) (ec70991_6921_1_3817 r I ec_h0 A C) (ec70991_6921_1_3816 r I ec_h0 A C)) h_2)))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3824 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (ec70991_6921_1_2063 r I ec_h0 A C) (ec70991_6921_1_944 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec70991_6921_1_2063 r I ec_h0 A C) (ec70991_6921_1_944 r I A C)) (ec70991_6921_1_3823 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3825 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (ec70991_6921_1_1481 r I A C (ec70991_6921_1_207 (ec70991_6921_1_60 (ec70991_6921_1_1459 I ec_h0 A C)) (ec70991_6921_1_943 r I A C))) (ec70991_6921_1_944 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec70991_6921_1_1481 r I A C (ec70991_6921_1_207 (ec70991_6921_1_60 (ec70991_6921_1_1459 I ec_h0 A C)) (ec70991_6921_1_943 r I A C))) (ec70991_6921_1_944 r I A C)) (@LE.le.{0} Real Real.instLE (ec70991_6921_1_2063 r I ec_h0 A C) (ec70991_6921_1_944 r I A C)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec70991_6921_1_1481 r I A C (ec70991_6921_1_207 (ec70991_6921_1_60 (ec70991_6921_1_1459 I ec_h0 A C)) (ec70991_6921_1_943 r I A C))) (ec70991_6921_1_944 r I A C)) (@LE.le.{0} Real Real.instLE (ec70991_6921_1_2063 r I ec_h0 A C) (ec70991_6921_1_944 r I A C))) (ec70991_6921_1_861 I A C (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec70991_6921_1_1481 r I A C (ec70991_6921_1_207 (ec70991_6921_1_60 (ec70991_6921_1_751 I A C (ec70991_6921_1_980 I ec_h0 _a))) (ec70991_6921_1_943 r I A C))) (ec70991_6921_1_944 r I A C)) (ec70991_6921_1_278 r n I ec_h0 A ec_h1 C h))) (ec70991_6921_1_3824 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3826 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (ec70991_6921_1_1870 r I ec_h0 A C) (ec70991_6921_1_944 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec70991_6921_1_1870 r I ec_h0 A C) (ec70991_6921_1_944 r I A C)) (@LE.le.{0} Real Real.instLE (ec70991_6921_1_1481 r I A C (ec70991_6921_1_207 (ec70991_6921_1_60 (ec70991_6921_1_1459 I ec_h0 A C)) (ec70991_6921_1_943 r I A C))) (ec70991_6921_1_944 r I A C)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec70991_6921_1_1870 r I ec_h0 A C) (ec70991_6921_1_944 r I A C)) (@LE.le.{0} Real Real.instLE (ec70991_6921_1_1481 r I A C (ec70991_6921_1_207 (ec70991_6921_1_60 (ec70991_6921_1_1459 I ec_h0 A C)) (ec70991_6921_1_943 r I A C))) (ec70991_6921_1_944 r I A C))) (@ec70991_6921_1_82 (ec70991_6921_1_379 I ec_h0 A C) (ec70991_6921_1_1459 I ec_h0 A C) (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec70991_6921_1_1481 r I A C (ec70991_6921_1_207 (ec70991_6921_1_60 _a) (ec70991_6921_1_943 r I A C))) (ec70991_6921_1_944 r I A C)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.homogenizingExponent.eq_1 I ec_h0 (ec70991_6921_1_89 I A C) (ec70991_6921_1_103 I A C)))) (ec70991_6921_1_3825 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3827 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_944 r I A C) (ec70991_6921_1_191 (ec70991_6921_1_1028 I A C u) (ec70991_6921_1_847 I ec_h0 A C u)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (hw : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u)) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec70991_6921_1_1870 r I ec_h0 A C) (ec70991_6921_1_944 r I A C) (ec70991_6921_1_191 (ec70991_6921_1_1028 I A C u) (ec70991_6921_1_847 I ec_h0 A C u)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mul (ec70991_6921_1_1395 r I A C) (ec70991_6921_1_1309 r I ec_h0 A C) (ec70991_6921_1_1028 I A C u) (ec70991_6921_1_847 I ec_h0 A C u) (ec70991_6921_1_1319 r n I ec_h0 A ec_h1 C h u hx (ec70991_6921_1_606 I A C)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.pow (ec70991_6921_1_943 r I A C) (ec70991_6921_1_100 I A u) hw (ec70991_6921_1_379 I ec_h0 A C))) (ec70991_6921_1_3826 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3828 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_6921_1_944 r I A C) (ec70991_6921_1_944 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (ec70991_6921_1_242 I ec_h0 A ec_h1 C ec_h2 u) (ec70991_6921_1_167 I ec_h0 A C u)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (hw : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ ec70991_6921_1_3706 r n I ec_h0 A ec_h1 C h ec_h2 u hx ht (ec70991_6921_1_3827 r n I ec_h0 A ec_h1 C h u hx hw)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3829 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_944 r I A C) (ec70991_6921_1_558 I ec_h0 A C ec_h2 u) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_6921_1_1546 r I A C) (ec70991_6921_1_944 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (ec70991_6921_1_724 I ec_h0 A ec_h1 C ec_h2 u) (ec70991_6921_1_558 I ec_h0 A C ec_h2 u)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (hw : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mul (ec70991_6921_1_1546 r I A C) (ec70991_6921_1_944 r I A C) (ec70991_6921_1_724 I ec_h0 A ec_h1 C ec_h2 u) (ec70991_6921_1_558 I ec_h0 A C ec_h2 u) (ec70991_6921_1_3828 r n I ec_h0 A ec_h1 C h ec_h2 u hx hw ht)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3830 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_6921_1_1546 r I A C) (ec70991_6921_1_944 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (ec70991_6921_1_724 I ec_h0 A ec_h1 C ec_h2 u) (ec70991_6921_1_558 I ec_h0 A C ec_h2 u)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (hw : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ ec70991_6921_1_3829 r n I ec_h0 A ec_h1 C h ec_h2 u hx hw ht (ec70991_6921_1_2647 r n I ec_h0 A ec_h1 C h ec_h2 u hx)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3831 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_1843 r I A C) (ec70991_6921_1_934 r I A C) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_191 (ec70991_6921_1_724 I ec_h0 A ec_h1 C ec_h2 u) (ec70991_6921_1_558 I ec_h0 A C ec_h2 u)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (hw : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec70991_6921_1_1843 r I A C) (ec70991_6921_1_934 r I A C) (ec70991_6921_1_191 (ec70991_6921_1_724 I ec_h0 A ec_h1 C ec_h2 u) (ec70991_6921_1_558 I ec_h0 A C ec_h2 u)) (ec70991_6921_1_3830 r n I ec_h0 A ec_h1 C h ec_h2 u hx hw ht)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3832 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_191 (ec70991_6921_1_724 I ec_h0 A ec_h1 C ec_h2 u) (ec70991_6921_1_558 I ec_h0 A C ec_h2 u)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (hw : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ ec70991_6921_1_3831 r n I ec_h0 A ec_h1 C h ec_h2 u hx hw ht (ec70991_6921_1_3666 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3833 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → ∀ {b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A}, @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) (ec70991_6921_1_28 I A) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_237 I ec_h0 A ec_h1 C ec_h2 u b) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (hw : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) ↦ @ec70991_6921_1_101 I A (ec70991_6921_1_28 I A) (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_237 I ec_h0 A ec_h1 C ec_h2 u i)) (ec70991_6921_1_3832 r n I ec_h0 A ec_h1 C h ec_h2 u hx hw ht)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3847 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_663 I A C ec70991_6921_1_129) r) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_663 I A C ec70991_6921_1_127) r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2646 r n I ec_h0 A ec_h1 C h

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3855 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u) → (∀ (a : A) (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u a i)) → (∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) → ∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_3845 r I A C) (ec70991_6921_1_3846 I ec_h0 A ec_h1 C ec_h2 u i) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u i)) (hw : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u)) (hy : ∀ (a : A) (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u a i)) (ht : ∀ (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))) r) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u a)) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.casesOn.{0} I A (fun (t : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i t → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_3845 r I A C) (ec70991_6921_1_3846 I ec_h0 A ec_h1 C ec_h2 u i)) i (fun (i_1 : I) (h_1 : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i (ec70991_6921_1_3834 I A i_1)) ↦ @ec70991_6921_1_3836 I A (ec70991_6921_1_3848 I A i_1) (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_3850 r I A C) (ec70991_6921_1_3846 I ec_h0 A ec_h1 C ec_h2 u i)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec70991_6921_1_207 (ec70991_6921_1_3849 I A C ec70991_6921_1_130) r) (ec70991_6921_1_3850 r I A C) (ec70991_6921_1_104 I A u i_1) (hx i_1) (@mul_le_mul_of_nonneg_right.{0} Real Real.instMul Real.instZero Real.instPreorder r (ec70991_6921_1_3851 I A C ec70991_6921_1_130) (ec70991_6921_1_3851 I A C ec70991_6921_1_127) (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@pow_le_pow_right₀.{0} Real Real.instMonoidWithZero Real.instPreorder (ec70991_6921_1_193 I A C) ec70991_6921_1_130 ec70991_6921_1_127 Real.instZeroLEOneClass ec70991_6921_1_145 (ec70991_6921_1_2643 r n I ec_h0 A ec_h1 C h) (@of_decide_eq_true (@LE.le.{0} Nat instLENat ec70991_6921_1_130 ec70991_6921_1_127) ec70991_6921_1_424 ((by (try delta Decidable.decide LE.le instLENat OfNat.ofNat instOfNatNat Nat.decLe); exact (@Eq.refl.{1} Bool Bool.true))))) (@ec70991_6921_1_1 ec70991_6921_1_169 ec70991_6921_1_155 r (@zero_le_one.{0} Real Real.instZero Real.instOne ec70991_6921_1_12 Real.instZeroLEOneClass) (ec70991_6921_1_333 r n I ec_h0 A ec_h1 C h)))) i (@ec70991_6921_1_3843 I A i (ec70991_6921_1_3848 I A i_1) h_1)) (fun (h_1 : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i (ec70991_6921_1_3838 I A)) ↦ @ec70991_6921_1_3836 I A (ec70991_6921_1_3852 I A) (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_3845 r I A C) (ec70991_6921_1_3846 I ec_h0 A ec_h1 C ec_h2 u i)) (@ec70991_6921_1_3844 r I A C (ec70991_6921_1_100 I A u) hw (ec70991_6921_1_3847 r n I ec_h0 A ec_h1 C h)) i (@ec70991_6921_1_3843 I A i (ec70991_6921_1_3852 I A) h_1)) (fun (a : A) (i_1 : I) (h_1 : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i (ec70991_6921_1_3840 I A a i_1)) ↦ @ec70991_6921_1_3836 I A (ec70991_6921_1_3853 I A a i_1) (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_3845 r I A C) (ec70991_6921_1_3846 I ec_h0 A ec_h1 C ec_h2 u i)) (@ec70991_6921_1_3844 r I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u a i_1) (hy a i_1) (ec70991_6921_1_3847 r n I ec_h0 A ec_h1 C h)) i (@ec70991_6921_1_3843 I A i (ec70991_6921_1_3853 I A a i_1) h_1)) (fun (a : A) (h_1 : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i (ec70991_6921_1_3841 I A a)) ↦ @ec70991_6921_1_3836 I A (ec70991_6921_1_3854 I A a) (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_3845 r I A C) (ec70991_6921_1_3846 I ec_h0 A ec_h1 C ec_h2 u i)) (@ec70991_6921_1_3844 r I A C (ec70991_6921_1_92 I A u a) (ht a) (ec70991_6921_1_3847 r n I ec_h0 A ec_h1 C h)) i (@ec70991_6921_1_3843 I A i (ec70991_6921_1_3854 I A a) h_1)) (fun (h_1 : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i (ec70991_6921_1_3835 I A)) ↦ @ec70991_6921_1_3753 r n I ec_h0 A ec_h1 C h ec_h2 u hx ht i (@ec70991_6921_1_3843 I A i (ec70991_6921_1_3835 I A) h_1)) (fun (h_1 : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i (ec70991_6921_1_3839 I A)) ↦ @ec70991_6921_1_3833 r n I ec_h0 A ec_h1 C h ec_h2 u hx hw ht i (@ec70991_6921_1_3843 I A i (ec70991_6921_1_3839 I A) h_1)) (fun (h_1 : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i (ec70991_6921_1_3837 I A)) ↦ @ec70991_6921_1_3749 r n I ec_h0 A ec_h1 C h ec_h2 u hx i (@ec70991_6921_1_3843 I A i (ec70991_6921_1_3837 I A) h_1)) (@Eq.refl.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) i)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3856 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_663 I A C

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- For such a point, all label entries and the z value have log size
at most m²⁰ r. -/
lemma short_label {u : LabelData I A} (hx : ∀ i, Short (M ^ 2 * r) (u.x i))
    (hw : Short (M ^ 12 * r) u.w)
    (hy : ∀ a i, Short (M ^ 12 * r) (u.y a i))
    (ht : ∀ a, Short (M ^ 12 * r) (u.t a)) :
    Short (M ^ 20 * r) (C.z u.x) ∧ ∀ i, Short (M ^ 20 * r) (C.label u i) := by
  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@And.intro (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_253 I A C u)) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_934 r I A C) (ec70991_6921_1_237 I ec_h0 A ec_h1 C ec_h2 u i)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec70991_6921_1_940 r I A C) (ec70991_6921_1_934 r I A C) (ec70991_6921_1_253 I A C u) (ec70991_6921_1_552 r n I ec_h0 A ec_h1 C h u hx) (@mul_le_mul_of_nonneg_right Real Real.instMul Real.instZero Real.instPreorder r (ec70991_6921_1_3856 I A C ec70991_6921_1_142) (ec70991_6921_1_3856 I A C ec70991_6921_1_127) (@IsOrderedRing.toMulPosMono Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@pow_le_pow_right₀ Real Real.instMonoidWithZero Real.instPreorder (ec70991_6921_1_193 I A C) ec70991_6921_1_142 ec70991_6921_1_127 Real.instZeroLEOneClass ec70991_6921_1_145 (ec70991_6921_1_2643 r n I ec_h0 A ec_h1 C h) (@of_decide_eq_true (@LE.le Nat instLENat ec70991_6921_1_142 ec70991_6921_1_127) ec70991_6921_1_413 ((by (try delta Decidable.decide LE.le instLENat OfNat.ofNat instOfNatNat Nat.decLe); exact (@Eq.refl Bool Bool.true))))) (@ec70991_6921_1_1 ec70991_6921_1_169 ec70991_6921_1_155 r (@zero_le_one Real Real.instZero Real.instOne ec70991_6921_1_12 Real.instZeroLEOneClass) (ec70991_6921_1_333 r n I ec_h0 A ec_h1 C h)))) (ec70991_6921_1_3855 r n I ec_h0 A ec_h1 C h ec_h2 u hx hw hy ht)))

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The target label

Choose the auxiliary t tuple so that the linear combination of the
Jacobian powers divides them all.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

open MvPolynomial

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ}
local notation "M" => (C.m : ℝ)

variable (C) in
/-- Target data including the gcd condition on t (all we use is divisibility). -/
structure Target (H : ℝ) (u : LabelData I A) : Prop where
  valid : C.Valid u
  w : u.w = 1
  sx : ∀ i, Short H (u.x i)
  sy : ∀ a i, Short H (u.y a i)
  sz : Short (M ^ 20 * H) (C.z u.x)
  size : ∀ i, Short (M ^ 20 * H) (C.label u i)
  jac_ne : ∀ a, C.jac u.x a ≠ 0
  dvd : ∀ a, C.linear u ∣ C.j u.x a

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_51 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Int :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_64 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_65 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → A → I → Int :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_75 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_77 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_143 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.j I A C ec_h0 ec_h1 x

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_147 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_22 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_149 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.label I A C ec_h0 ec_h1 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_235 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_147 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_270 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.mk I A x ec9403_3318_1_90 y

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_300 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec9403_3318_1_235 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_340 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec9403_3318_1_235 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_344 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec9403_3318_1_235 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_406 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_56 (ec9403_3318_1_235 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_378

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_377

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_363

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_429

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_411

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_431

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_23) :=
  ec9403_3318_1_85 ec9403_3318_1_73 ec9403_3318_1_225

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_435

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_473 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_74 (ec9403_3318_1_27 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_438

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_479 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec9403_3318_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec9403_3318_1_36 ec9403_3318_1_125 ec9403_3318_1_228

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec9403_3318_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec9403_3318_1_41 ec9403_3318_1_125 ec9403_3318_1_217

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_481 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_5 ec9403_3318_1_125 ec9403_3318_1_243

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_21 ec9403_3318_1_125 ec9403_3318_1_226

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_470

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_475

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_504 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_415 n (ec9403_3318_1_147 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_484

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_496

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_520 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_473 I A C ec9403_3318_1_99

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_521 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_473 I A C ec9403_3318_1_86

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_522 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) ec9403_3318_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) ec9403_3318_1_60 ec9403_3318_1_200 ec9403_3318_1_325

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_511

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_525 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27056) ec9403_3318_1_15) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27056) ec9403_3318_1_15 (ec9403_3318_1_235 I A C) ec9403_3318_1_336

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_515

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_528 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_16) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_82 ec9403_3318_1_125 (ec9403_3318_1_406 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_529 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec9403_3318_1_11) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) ec9403_3318_1_11 (ec9403_3318_1_235 I A C) ec9403_3318_1_297

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_541 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_521 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_542 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_520 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_527

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_558 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_524

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_562 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_415 (ec9403_3318_1_147 I A C) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_563 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec9403_3318_1_542 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_571 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec9403_3318_1_541 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_573 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_558

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_584 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_87) :=
  ec9403_3318_1_151 ec9403_3318_1_68 ec9403_3318_1_458

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_585 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_542 I A C) (ec9403_3318_1_7 H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_589 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_541 I A C) (ec9403_3318_1_7 H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec9403_3318_1_111) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec9403_3318_1_111 ec9403_3318_1_73 ec9403_3318_1_479

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_573

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_602 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_164 (ec9403_3318_1_520 I A C) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_605 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_164 (ec9403_3318_1_521 I A C) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_612 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ Real.exp (ec9403_3318_1_602 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_620 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_605 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_624 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_605 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_626 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_602 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec9403_3318_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec9403_3318_1_6 ec9403_3318_1_493 ec9403_3318_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_632 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec9403_3318_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec9403_3318_1_52 ec9403_3318_1_472 ec9403_3318_1_292

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_635 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_109 ec9403_3318_1_200 ec9403_3318_1_481

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_642 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_100) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_283 n (ec9403_3318_1_528 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_645 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec9403_3318_1_626 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_647 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec9403_3318_1_624 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_16) :=
  ec9403_3318_1_82 ec9403_3318_1_488 ec9403_3318_1_331

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec9403_3318_1_244 ec9403_3318_1_584

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_692 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_705 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec9403_3318_1_134) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec9403_3318_1_134 ec9403_3318_1_68 ec9403_3318_1_596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_706 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_232 (ec9403_3318_1_642 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_722 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_100) :=
  fun (n : Real) ↦ ec9403_3318_1_283 n ec9403_3318_1_651

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_725 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec9403_3318_1_102) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec9403_3318_1_102 ec9403_3318_1_493 ec9403_3318_1_480

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_726 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec9403_3318_1_46) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) ec9403_3318_1_46 (ec9403_3318_1_605 I A C H) ec9403_3318_1_341

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_727 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_94 ec9403_3318_1_493 ec9403_3318_1_483

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_728 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec9403_3318_1_100) :=
  ec9403_3318_1_145 ec9403_3318_1_73 ec9403_3318_1_651

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_729 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_379 (ec9403_3318_1_432 (ec9403_3318_1_147 I A C) ec9403_3318_1_359)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_738 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) ec9403_3318_1_33) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5484) ec9403_3318_1_33 (ec9403_3318_1_626 I A C H) ec9403_3318_1_304

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_739 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) ec9403_3318_1_47) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9268) ec9403_3318_1_47 (ec9403_3318_1_624 I A C H) ec9403_3318_1_319

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_751 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) ec9403_3318_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) ec9403_3318_1_104 ec9403_3318_1_493 ec9403_3318_1_522

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_761 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_773 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec9403_3318_1_232 (ec9403_3318_1_722 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_783 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_785 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec9403_3318_1_232 ec9403_3318_1_728

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_792 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_729 I A C ec9403_3318_1_282

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_795 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27056) ec9403_3318_1_89) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27056) ec9403_3318_1_89 (ec9403_3318_1_542 I A C) (ec9403_3318_1_525 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_799 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec9403_3318_1_92) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) ec9403_3318_1_92 (ec9403_3318_1_541 I A C) (ec9403_3318_1_529 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_803 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_729 I A C ec9403_3318_1_356

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_811 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_620 I A C H (ec9403_3318_1_605 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_814 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_159) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_159 ec9403_3318_1_493 ec9403_3318_1_635

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_819 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_825 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_835 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_146 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_605 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_836 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_389 (ec9403_3318_1_792 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_839 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_389 (ec9403_3318_1_803 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_844 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_34 (ec9403_3318_1_835 I A C H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_853 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_835 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_862 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) ec9403_3318_1_91) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9268) ec9403_3318_1_91 (ec9403_3318_1_541 I A C) (ec9403_3318_1_739 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_865 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) ec9403_3318_1_106) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5484) ec9403_3318_1_106 (ec9403_3318_1_542 I A C) (ec9403_3318_1_738 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_866 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_146 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_835 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_871 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_839 I A C ec9403_3318_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_873 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_8) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_113 (ec9403_3318_1_835 I A C H) ec9403_3318_1_347

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_878 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_34 (ec9403_3318_1_866 I A ec_h2 C H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_879 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec9403_3318_1_108) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) ec9403_3318_1_108 (ec9403_3318_1_624 I A C H) (ec9403_3318_1_726 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_883 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_886 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_150) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_150 (ec9403_3318_1_626 I A C H) ec9403_3318_1_727

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_890 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) ec9403_3318_1_153) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9268) ec9403_3318_1_153 (ec9403_3318_1_7 H) (ec9403_3318_1_862 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_891 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) ec9403_3318_1_141) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) ec9403_3318_1_141 (ec9403_3318_1_626 I A C H) ec9403_3318_1_751

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_892 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) ec9403_3318_1_163) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5484) ec9403_3318_1_163 (ec9403_3318_1_7 H) (ec9403_3318_1_865 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_895 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_146 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_899 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_293 ec9403_3318_1_801 (ec9403_3318_1_562 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_900 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_908 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_895 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_911 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_23) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_85 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_333

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_912 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4398046511224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_2) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4398046511224) ec9403_3318_1_2 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_324

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_914 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_8) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_113 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_347

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_924 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_936 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_938 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_940 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_957 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_507 (ec9403_3318_1_871 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_958 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_517 (ec9403_3318_1_871 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_961 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_146 (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_962 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_254) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_254 (ec9403_3318_1_626 I A C H) ec9403_3318_1_814

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_964 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_961 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_965 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019400) ec9403_3318_1_9) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019400) ec9403_3318_1_9 (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_334

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_966 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_23) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_85 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_844 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_975 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_291 ec9403_3318_1_857 (ec9403_3318_1_562 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_976 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_979 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_986 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_81) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_161 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_873 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_987 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec9403_3318_1_35) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec9403_3318_1_35 (ec9403_3318_1_961 I A ec_h2 C H) ec9403_3318_1_320

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_988 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_260) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_260 (ec9403_3318_1_542 I A C) (ec9403_3318_1_886 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_996 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_242 (ec9403_3318_1_986 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1001 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_323) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_323 (ec9403_3318_1_7 H) (ec9403_3318_1_988 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1003 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_301) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_301 (ec9403_3318_1_542 I A C) (ec9403_3318_1_962 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1004 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_836 I A C (ec9403_3318_1_855 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1005 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_839 I A C (ec9403_3318_1_849 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1018 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_291 (ec9403_3318_1_975 I A C) (ec9403_3318_1_627 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1019 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_23) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_85 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_878 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1020 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_377) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_377 (ec9403_3318_1_7 H) (ec9403_3318_1_1003 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1022 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_378) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_378 (ec9403_3318_1_235 I A C) (ec9403_3318_1_1001 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1026 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_81) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_161 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_914 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1027 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4398046511224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_105) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4398046511224) ec9403_3318_1_105 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_912 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1028 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_87) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_151 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1019 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1033 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_244 (ec9403_3318_1_1028 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1042 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_429) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_429 (ec9403_3318_1_235 I A C) (ec9403_3318_1_1020 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1043 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_156) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1026 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1046 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_291 (ec9403_3318_1_1018 I A C n) (ec9403_3318_1_504 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1048 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1049 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_3318_1_87) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_151 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_911 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1052 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) ec9403_3318_1_81) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_161 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_914 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1060 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_242 (ec9403_3318_1_1052 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1061 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_244 (ec9403_3318_1_1049 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1069 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4398046511224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_169) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4398046511224) ec9403_3318_1_169 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_1027 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1070 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_411) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_411 (ec9403_3318_1_624 I A C H) (ec9403_3318_1_1022 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1071 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec9403_3318_1_97) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec9403_3318_1_97 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_987 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1072 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_435) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_435 ec9403_3318_1_488 (ec9403_3318_1_1042 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1076 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4398046511224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_208) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4398046511224) ec9403_3318_1_208 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1069 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1081 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1086 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_470) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_470 (ec9403_3318_1_63 n) (ec9403_3318_1_1072 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1087 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_438) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_438 (ec9403_3318_1_541 I A C) (ec9403_3318_1_1070 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1094 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4398046511224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_295) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4398046511224) ec9403_3318_1_295 (ec9403_3318_1_602 I A C H) (ec9403_3318_1_1076 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1096 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_484) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_484 (ec9403_3318_1_184 A ec_h2) (ec9403_3318_1_1086 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1100 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_475) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_475 ec9403_3318_1_488 (ec9403_3318_1_1087 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1104 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_496) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_496 (ec9403_3318_1_63 n) (ec9403_3318_1_1100 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1108 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_515) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_515 ec9403_3318_1_73 (ec9403_3318_1_1104 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1109 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) ec9403_3318_1_527) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) ec9403_3318_1_527 ec9403_3318_1_68 (ec9403_3318_1_1108 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1113 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4398046511224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_363) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4398046511224) ec9403_3318_1_363 (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_1094 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1116 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1128 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_511) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_511 (ec9403_3318_1_964 I A ec_h2 C H) (ec9403_3318_1_1096 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1138 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4398046511224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) ec9403_3318_1_431) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4398046511224) ec9403_3318_1_431 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_1113 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1140 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1152 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_524) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_524 (ec9403_3318_1_908 I A ec_h2 C H) (ec9403_3318_1_1128 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1153 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_558) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_558 ec9403_3318_1_73 (ec9403_3318_1_1152 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1158 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) ec9403_3318_1_573) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) ec9403_3318_1_573 ec9403_3318_1_68 (ec9403_3318_1_1153 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1166 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1288 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_899 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1289 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_147 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1505 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_602 I A C H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1506 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_961 I A ec_h2 C H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1508 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_895 I A ec_h2 C H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1518 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Int :=
  fun (I A : Type) ↦ ec9403_3318_1_51 I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1519 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → A → I → Int :=
  fun (I A : Type) ↦ ec9403_3318_1_65 I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1520 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_602 I A C H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1521 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_270 I A x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1522 :
    (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_961 I A ec_h2 C H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1523 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → I → Int :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1518 I A (ec9403_3318_1_1521 I A x y t)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1526 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → (A → I → Int) → (A → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_77 I A C (ec9403_3318_1_1523 I A x y t)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1527 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1520 I A C H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1528 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1521 I A x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1531 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → I → Int :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1523 I A x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1532 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → (A → I → Int) → (A → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1526 I A C x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1533 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → I → Int :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1531 I A x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1536 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1528 I A x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1537 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → (A → I → Int) → (A → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1532 I A C x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1538 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → (A → I → Int) → (A → Int) → A → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : I → Int) (y : A → I → Int) (t : A → Int) (a : A) (i : I) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec9403_3318_1_452 I) ec9403_3318_1_79) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec9403_3318_1_452 I) ec9403_3318_1_79) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec9403_3318_1_1533 I A x y t)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)

namespace Target

variable {u : LabelData I A} (t : C.Target H u)
include t

lemma j_ne (a : A) : C.j u.x a ≠ 0 := pow_ne_zero _ (t.jac_ne _)

lemma linear_ne : C.linear u ≠ 0 :=
  ne_zero_of_dvd_ne_zero (t.j_ne C.star) (t.dvd _)

lemma twist_ne : C.twist u.x ≠ 0 := pow_ne_zero _ t.valid.1

lemma d_ne : C.label u .d ≠ 0 := mul_ne_zero (t.j_ne _) t.twist_ne

lemma b_ne : C.label u .b ≠ 0 :=
  mul_ne_zero (mul_ne_zero t.linear_ne
    (mul_ne_zero (pow_ne_zero _ t.valid.1)
      (pow_ne_zero _ (t.w.trans_ne one_ne_zero)))) (t.j_ne _)

end Target

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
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

variable (C) in
/-- Mean appearing in the statement. -/
@[expose] def score (x : I → ℤ) (y : A → I → ℤ) (c : Place ℚ → A) : ℝ :=
  mean (fun v =>
    log (v.abv (C.jac x (c v))) - arch v (∑ i, log |(y (c v) i : ℝ)|))

variable {n H : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_11 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_36 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.w I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_44 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.d I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_88 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.r I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_105 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_130 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_160 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_172 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_173 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → A → I → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_177 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_178 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Type :=
  fun (I A : Type) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_181 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_184 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.T I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_190 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec1702_3440_1_90

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_196 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec1702_3440_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec1702_3440_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec1702_3440_1_74

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_200 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec1702_3440_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec1702_3440_1_96

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_101

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_204 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec1702_3440_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec1702_3440_1_158) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec1702_3440_1_158

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_210 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec1702_3440_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec1702_3440_1_120) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec1702_3440_1_120

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_215 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) ec1702_3440_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) ec1702_3440_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) ec1702_3440_1_61

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec1702_3440_1_74

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_75

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_238 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec1702_3440_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec1702_3440_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec1702_3440_1_43

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_239 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) ec1702_3440_1_75 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889848) ec1702_3440_1_75

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec1702_3440_1_120

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_90

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec1702_3440_1_158

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec1702_3440_1_43

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_273 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec1702_3440_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec1702_3440_1_101

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) ec1702_3440_1_61

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_315 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec1702_3440_1_201 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_201) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec1702_3440_1_201

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_323 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec1702_3440_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec1702_3440_1_214

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_324 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec1702_3440_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec1702_3440_1_270) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec1702_3440_1_270

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_328 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_259 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_259) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec1702_3440_1_259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_331 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_134 (ec1702_3440_1_172 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_245

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec1702_3440_1_266 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec1702_3440_1_266

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_351 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec1702_3440_1_229 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec1702_3440_1_229) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec1702_3440_1_229

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_362 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_134 (ec1702_3440_1_184 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_367 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) ec1702_3440_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) ec1702_3440_1_278) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) ec1702_3440_1_278

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec1702_3440_1_270

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec1702_3440_1_249 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec1702_3440_1_249

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_407 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec1702_3440_1_245 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_245) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec1702_3440_1_245

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_408 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) ec1702_3440_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_235) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889848) ec1702_3440_1_235

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_427 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.linear I A C ec_h0 ec_h1 ec_h2 u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_433 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) (nat_lit 1)) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) (nat_lit 1) (ec1702_3440_1_60 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 117520))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_435 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_445 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_173 I A u (ec1702_3440_1_177 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_455 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  fun (n : Real) ↦ ec1702_3440_1_160 (ec1702_3440_1_60 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_494 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.label I A C ec_h0 ec_h1 ec_h2 u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_502 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_524 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec1702_3440_1_332 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_332) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec1702_3440_1_332

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec1702_3440_1_385 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_535 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_548 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  ec1702_3440_1_11 ec1702_3440_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_560 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec1702_3440_1_331 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_610 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.twist I A C ec_h0 (ec1702_3440_1_181 I A u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_646 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_502 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_694 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec1702_3440_1_502 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_736 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.homogenizingExponent I ec_h0 (ec1702_3440_1_172 I A C) (ec1702_3440_1_184 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_745 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec1702_3440_1_502 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_755 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_494 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_44 I A)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_776 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_494 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_88 I A)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_840 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_494 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_36 I A)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_853 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec1702_3440_1_502 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_861 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec1702_3440_1_502 I A C)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_240 :
    Nat :=
  Nat.mul (nat_lit 2) ec70422_1120_1_232

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_ValuationSubrings
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Valuation subrings and centers

At a place of residue characteristic larger than every standard integer, the logarithmic
absolute value vanishes on the elements algebraic over ℚ. At the remaining places,
`Place.trim` removes bounded errors by an additive projection. In both cases
the valuation ring `Place.O` contains the algebraic elements, so points on a
proper variety over a number field have centers.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic]
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]

namespace Place

variable (v : M.Place F)

variable [M.NumberFieldTheory F]

lemma mem_O_moving (h : v.Moving) {x : M.ty F} : x ∈ v.O ↔ v.abv x ≤ 1 := by
  rw [v.mem_O, v.trim_moving h, M.logAbs_apply]
  exact ⟨fun h1 => le_of_not_gt fun h2 => (M.log_pos h2).not_ge h1, M.log_nonpos (v.abv.nonneg _)⟩

end Place

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_NumberFieldJacobian
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number-field Jacobian inequality

`NumberFieldJacobianBound` bounds the mean gain of a finite system of
logarithmic charts on a function field evaluated in an internal number
field of bounded degree. The gain includes a truncation penalty and
the bound is the log root discriminant plus an asymptotic error.

`Northcott` treats elements of bounded height.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open Module

universe u

variable {C : Type u} (M : ManySortedModel C) (F : Fam C)
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]

/-- The bridge output. The event is outside even the degree bound and
the size of the chart system. -/
def ArithmeticEvent :=
  ∀ (C : Type u) (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)],
  ManySortedModel.Event fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory F],
    NumberFieldJacobianBound M F ∧ Northcott M F

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_VectorMap
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective operations on additive maps and linear maps

Elimination-oriented automation; to produce a bundled additive or linear
map, give the algorithm for its evaluation (use `eff_intro`). To produce an
equivalence, give algorithms in both directions (use `eff_split`).
When stating automation rules, prefer bundled conclusions.

Linear map and equivalence evaluation rules here cover semilinear
maps; most operations are just for linear maps (over general semirings).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Vector

open Function


section Linear


/-! Coercion tests -/

@[reducible] noncomputable def ec80916_14547_1_0 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec80916_14547_1_1 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec80916_14547_1_2 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec80916_14547_1_0

@[reducible] noncomputable def ec80916_14547_1_3 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec80916_14547_1_1

@[reducible] noncomputable def ec80916_14547_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec80916_14547_1_0

@[reducible] noncomputable def ec80916_14547_1_8.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (R : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (Semiring.{u_1} R) fun [inst : Semiring.{u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (M : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (AddCommMonoid.{u_1} M) fun [inst_1 : AddCommMonoid.{u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (@Module.{u_1, u_1} R M inst inst_1) fun [inst_3 : @Module.{u_1, u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@Module.End.{u_1, u_1} R M inst inst_1 inst_3) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M M inst inst inst_1 inst_1 inst_3 inst_3 inst_2 inst_2 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) (@OfNat.ofNat.{u_1} (@Module.End.{u_1, u_1} R M inst inst_1 inst_3) (nat_lit 1) (@One.toOfNat1.{u_1} (@Module.End.{u_1, u_1} R M inst inst_1 inst_3) (@Module.End.instOne.{u_1, u_1} R M inst inst_1 inst_3)))

@[reducible] noncomputable def ec80916_14547_1_10.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (R : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (Semiring.{u_1} R) fun [inst : Semiring.{u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (M : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (AddCommMonoid.{u_1} M) fun [inst_1 : AddCommMonoid.{u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (@Module.{u_1, u_1} R M inst inst_1) fun [inst_3 : @Module.{u_1, u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (N : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (AddCommMonoid.{u_1} N) fun [inst_4 : AddCommMonoid.{u_1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} N) fun [inst_5 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (@Module.{u_1, u_1} R N inst inst_4) fun [inst_6 : @Module.{u_1, u_1} R N inst inst_4] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} N inst_5 (@OfNat.ofNat.{u_1} N (nat_lit 0) (@Zero.toOfNat0.{u_1} N (@AddZero.toZero.{u_1} N (@AddZeroClass.toAddZero.{u_1} N (@AddMonoid.toAddZeroClass.{u_1} N (@AddCommMonoid.toAddMonoid.{u_1} N inst_4))))))) (@OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M N inst inst inst_1 inst_4 inst_3 inst_6 inst_2 inst_5 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) (@OfNat.ofNat.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (nat_lit 0) (@Zero.toOfNat0.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (@LinearMap.instZero.{u_1, u_1, u_1, u_1} R R M N inst inst inst_1 inst_4 inst_3 inst_6 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))))))

@[reducible] noncomputable def ec80916_14547_1_13.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (R : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (Semiring.{u_1} R) fun [inst : Semiring.{u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (M : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (AddCommMonoid.{u_1} M) fun [inst_1 : AddCommMonoid.{u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (@Module.{u_1, u_1} R M inst inst_1) fun [inst_3 : @Module.{u_1, u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@Module.End.{u_1, u_1} R M inst inst_1 inst_3 → @Module.End.{u_1, u_1} R M inst inst_1 inst_3 → @Module.End.{u_1, u_1} R M inst inst_1 inst_3) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (@Module.End.{u_1, u_1} R M inst inst_1 inst_3) (fun (f : @Module.End.{u_1, u_1} R M inst inst_1 inst_3) ↦ @Module.End.{u_1, u_1} R M inst inst_1 inst_3 → @Module.End.{u_1, u_1} R M inst inst_1 inst_3) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M M inst inst inst_1 inst_1 inst_3 inst_3 inst_2 inst_2 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) fun (x : @Module.End.{u_1, u_1} R M inst inst_1 inst_3) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (@Module.End.{u_1, u_1} R M inst inst_1 inst_3) (fun (g : @Module.End.{u_1, u_1} R M inst inst_1 inst_3) ↦ @Module.End.{u_1, u_1} R M inst inst_1 inst_3) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M M inst inst inst_1 inst_1 inst_3 inst_3 inst_2 inst_2 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) fun (x : @Module.End.{u_1, u_1} R M inst inst_1 inst_3) ↦ @OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M M inst inst inst_1 inst_1 inst_3 inst_3 inst_2 inst_2 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) fun (f g : @Module.End.{u_1, u_1} R M inst inst_1 inst_3) ↦ @HMul.hMul.{u_1, u_1, u_1} (@Module.End.{u_1, u_1} R M inst inst_1 inst_3) (@Module.End.{u_1, u_1} R M inst inst_1 inst_3) (@Module.End.{u_1, u_1} R M inst inst_1 inst_3) (@instHMul.{u_1} (@Module.End.{u_1, u_1} R M inst inst_1 inst_3) (@Module.End.instMul.{u_1, u_1} R M inst inst_1 inst_3)) f g

@[reducible] noncomputable def ec80916_14547_1_18.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (R : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (Semiring.{u_1} R) fun [inst : Semiring.{u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (M : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (AddCommMonoid.{u_1} M) fun [inst_1 : AddCommMonoid.{u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (@Module.{u_1, u_1} R M inst inst_1) fun [inst_3 : @Module.{u_1, u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (N : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (AddCommGroup.{u_1} N) fun [inst_4 : AddCommGroup.{u_1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (@Module.{u_1, u_1} R N inst (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4)) fun [inst_5 : @Module.{u_1, u_1} R N inst (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4)] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} N) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} N] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (N → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} N (fun (x : N) ↦ N) inst_6 fun (x : N) ↦ inst_6) fun (x : N) ↦ @Neg.neg.{u_1} N (@NegZeroClass.toNeg.{u_1} N (@SubNegZeroMonoid.toNegZeroClass.{u_1} N (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} N (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} N (@AddCommGroup.toDivisionAddCommMonoid.{u_1} N inst_4))))) x) (@OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5 → @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5) (fun (f : @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5) ↦ @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M N inst inst inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5 inst_2 inst_6 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) fun (x : @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5) ↦ @OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M N inst inst inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5 inst_2 inst_6 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) fun (f : @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5) ↦ @Neg.neg.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 (@AddCommGroup.toAddCommMonoid.{u_1} N inst_4) inst_3 inst_5) (@LinearMap.instNeg.{u_1, u_1, u_1, u_1} R R M N inst inst inst_1 inst_4 inst_3 inst_5 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) f)

@[reducible] noncomputable def ec80916_14547_1_22.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (R : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (Semiring.{u_1} R) fun [inst : Semiring.{u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (M : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (AddCommMonoid.{u_1} M) fun [inst_1 : AddCommMonoid.{u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (@Module.{u_1, u_1} R M inst inst_1) fun [inst_3 : @Module.{u_1, u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (N : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (AddCommMonoid.{u_1} N) fun [inst_4 : AddCommMonoid.{u_1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} N) fun [inst_5 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (@Module.{u_1, u_1} R N inst inst_4) fun [inst_6 : @Module.{u_1, u_1} R N inst inst_4] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (N → N → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} N (fun (x : N) ↦ N → N) inst_5 fun (x : N) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} N (fun (y : N) ↦ N) inst_5 fun (x : N) ↦ inst_5) fun (x y : N) ↦ @HAdd.hAdd.{u_1, u_1, u_1} N N N (@instHAdd.{u_1} N (@AddCommMagma.toAdd.{u_1} N (@AddCommSemigroup.toAddCommMagma.{u_1} N (@AddCommMonoid.toAddCommSemigroup.{u_1} N inst_4)))) x y) (@OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6 → @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6 → @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (fun (f : @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) ↦ @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6 → @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M N inst inst inst_1 inst_4 inst_3 inst_6 inst_2 inst_5 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) fun (x : @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (fun (g : @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) ↦ @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M N inst inst inst_1 inst_4 inst_3 inst_6 inst_2 inst_5 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) fun (x : @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) ↦ @OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R M N inst inst inst_1 inst_4 inst_3 inst_6 inst_2 inst_5 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst))) fun (f g : @LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) ↦ @HAdd.hAdd.{u_1, u_1, u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (@instHAdd.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R inst inst (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)) M N inst_1 inst_4 inst_3 inst_6) (@LinearMap.instAdd.{u_1, u_1, u_1, u_1} R R M N inst inst inst_1 inst_4 inst_3 inst_6 (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R inst)))) f g)

@[reducible] noncomputable def ec80916_14547_1_34.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → CommSemiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @CommRing.toCommSemiring.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_36.{u_1} :
    (R : Type u_1) → [self : OfNat.{u_1} R (nat_lit 0)] → R :=
  fun (R : Type u_1) ↦ @OfNat.ofNat.{u_1} R (nat_lit 0)

@[reducible] noncomputable def ec80916_14547_1_37.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} R inst

@[reducible] noncomputable def ec80916_14547_1_38.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Ring.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @CommRing.toRing.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_39.{u_1} :
    (R : Type u_1) → [self : HAdd.{u_1, u_1, u_1} R R R] → R → R → R :=
  fun (R : Type u_1) ↦ @HAdd.hAdd.{u_1, u_1, u_1} R R R

@[reducible] noncomputable def ec80916_14547_1_40.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @CommSemiring.toSemiring.{u_1} R (ec80916_14547_1_34.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_41.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → AddCommGroup.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @Ring.toAddCommGroup.{u_1} R (ec80916_14547_1_38.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_42.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @Semiring.toAddCommMonoid.{u_1} R (ec80916_14547_1_40.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_43.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @AddCommGroup.toAddCommMonoid.{u_1} R (ec80916_14547_1_41.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_44.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Distrib.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @instDistribOfSemiring.{u_1} R (ec80916_14547_1_40.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_45.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → @Module.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (@Semiring.toAddCommMonoid.{u_1} R (ec80916_14547_1_40.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @Semiring.toModule.{u_1} R (ec80916_14547_1_40.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_46.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (R → R) :=
  fun (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} R (fun (x : R) ↦ R) inst fun (x : R) ↦ inst

@[reducible] noncomputable def ec80916_14547_1_47.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Mul.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @Distrib.toMul.{u_1} R (ec80916_14547_1_44.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_48.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → @RingHom.{u_1, u_1} R R (@Semiring.toNonAssocSemiring.{u_1} R (ec80916_14547_1_40.{u_1} R inst)) (@Semiring.toNonAssocSemiring.{u_1} R (ec80916_14547_1_40.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R (ec80916_14547_1_40.{u_1} R inst))

@[reducible] noncomputable def ec80916_14547_1_49.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → One.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @AddMonoidWithOne.toOne.{u_1} R (@AddGroupWithOne.toAddMonoidWithOne.{u_1} R (@Ring.toAddGroupWithOne.{u_1} R (ec80916_14547_1_38.{u_1} R inst)))

@[reducible] noncomputable def ec80916_14547_1_50.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @MulZeroClass.toZero.{u_1} R (@instMulZeroClassOfSemiring.{u_1} R (ec80916_14547_1_40.{u_1} R inst))

@[reducible] noncomputable def ec80916_14547_1_51.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Add.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @Distrib.toAdd.{u_1} R (ec80916_14547_1_44.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_52.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → @DistribSMul.{u_1, u_1} R R (@AddMonoid.toAddZeroClass.{u_1} R (@AddCommMonoid.toAddMonoid.{u_1} R (@NonUnitalNonAssocSemiring.toAddCommMonoid.{u_1} R (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{u_1} R (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{u_1} R (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{u_1} R (@CommRing.toNonUnitalCommRing.{u_1} R inst))))))) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @instDistribSMul.{u_1} R (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{u_1} R (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{u_1} R (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{u_1} R (@CommRing.toNonUnitalCommRing.{u_1} R inst))))

@[reducible] noncomputable def ec80916_14547_1_53.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → AddZeroClass.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @AddMonoid.toAddZeroClass.{u_1} R (@AddCommMonoid.toAddMonoid.{u_1} R (ec80916_14547_1_42.{u_1} R inst))

@[reducible] noncomputable def ec80916_14547_1_54.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Neg.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @NegZeroClass.toNeg.{u_1} R (@SubNegZeroMonoid.toNegZeroClass.{u_1} R (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} R (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} R (@AddCommGroup.toDivisionAddCommMonoid.{u_1} R (ec80916_14547_1_41.{u_1} R inst)))))

@[reducible] noncomputable def ec80916_14547_1_55.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @AddZero.toZero.{u_1} R (@AddZeroClass.toAddZero.{u_1} R (ec80916_14547_1_53.{u_1} R inst))

@[reducible] noncomputable def ec80916_14547_1_57.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_37.{u_1} R inst_1 (@ec80916_14547_1_36.{u_1} R (@Zero.toOfNat0.{u_1} R (ec80916_14547_1_50.{u_1} R inst)))

@[reducible] noncomputable def ec80916_14547_1_58.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (R → R → R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} R (fun (x : R) ↦ R → R) inst fun (x : R) ↦ ec80916_14547_1_46.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_61.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → [inst_1 : AddCommMonoid.{u_1} R] → [inst_2 : @Module.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst)] → [inst_3 : @Module.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) inst_1] → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R] → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R] → (σ : @RingHom.{u_1, u_1} R R (@Semiring.toNonAssocSemiring.{u_1} R (ec80916_14547_1_40.{u_1} R inst)) (@Semiring.toNonAssocSemiring.{u_1} R (ec80916_14547_1_40.{u_1} R inst))) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) σ R R (ec80916_14547_1_42.{u_1} R inst) inst_1 inst_2 inst_3) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repLinearMap.{u_1, u_1, u_1, u_1} R R R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_62.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → Mul.{u_1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @Module.End.instMul.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_63.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → One.{u_1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @Module.End.instOne.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_64.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → {β : @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst))] → [(x : @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) → β x) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst))

@[reducible] noncomputable def ec80916_14547_1_65.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → (x : Nat) → [self : OfNat.{u_1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) x] → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @OfNat.ofNat.{u_1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst))

@[reducible] noncomputable def ec80916_14547_1_66.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (R → R) (ec80916_14547_1_46.{u_1} R inst_1) fun (x : R) ↦ @Neg.neg.{u_1} R (ec80916_14547_1_54.{u_1} R inst) x

@[reducible] noncomputable def ec80916_14547_1_67.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → [inst_1 : AddCommMonoid.{u_1} R] → [@Module.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst)] → [@Module.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) inst_1] → Type u_1 :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_68.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_58.{u_1} R inst_1 fun (x y : R) ↦ @ec80916_14547_1_39.{u_1} R (@instHAdd.{u_1} R (ec80916_14547_1_51.{u_1} R inst)) x y

@[reducible] noncomputable def ec80916_14547_1_69.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_58.{u_1} R inst_1 fun (x y : R) ↦ @HMul.hMul.{u_1, u_1, u_1} R R R (@instHMul.{u_1} R (ec80916_14547_1_47.{u_1} R inst)) x y

@[reducible] noncomputable def ec80916_14547_1_71.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → Neg.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (@AddCommGroup.toAddCommMonoid.{u_1} R (ec80916_14547_1_41.{u_1} R inst)) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @LinearMap.instNeg.{u_1, u_1, u_1, u_1} R R R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_41.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_72.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → Add.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @LinearMap.instAdd.{u_1, u_1, u_1, u_1} R R R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_73.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → Zero.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @LinearMap.instZero.{u_1, u_1, u_1, u_1} R R R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_74.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → {β : @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst))] → [(x : @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) → β x) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst))

@[reducible] noncomputable def ec80916_14547_1_75.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @ec80916_14547_1_61.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) inst_1 inst_1 (ec80916_14547_1_48.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_76.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_43.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @ec80916_14547_1_61.{u_1} R inst (ec80916_14547_1_43.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) inst_1 inst_1 (ec80916_14547_1_48.{u_1} R inst)

@[reducible] noncomputable def ec80916_14547_1_78.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (ec80916_14547_1_75.{u_1} R inst inst_1)

@[reducible] noncomputable def ec80916_14547_1_81.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @ec80916_14547_1_64.{u_1} R inst (fun (y : @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) ↦ @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (ec80916_14547_1_75.{u_1} R inst inst_1) fun (x : @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) ↦ ec80916_14547_1_75.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_82.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (ec80916_14547_1_75.{u_1} R inst inst_1) (@OfNat.ofNat.{u_1} (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (nat_lit 0) (@Zero.toOfNat0.{u_1} (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (ec80916_14547_1_73.{u_1} R inst)))

@[reducible] noncomputable def ec80916_14547_1_84.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @ec80916_14547_1_74.{u_1} R inst (fun (y : @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) ↦ @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (ec80916_14547_1_75.{u_1} R inst inst_1) fun (x : @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) ↦ ec80916_14547_1_75.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_86.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (@ec80916_14547_1_64.{u_1} R inst (fun (x : @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) ↦ @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (ec80916_14547_1_75.{u_1} R inst inst_1) fun (x : @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) ↦ ec80916_14547_1_81.{u_1} R inst inst_1)

@[reducible] noncomputable def ec80916_14547_1_87.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (@ec80916_14547_1_74.{u_1} R inst (fun (f : @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) ↦ @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (ec80916_14547_1_75.{u_1} R inst inst_1) fun (x : @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) ↦ ec80916_14547_1_84.{u_1} R inst inst_1) fun (f g : @ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) ↦ @HAdd.hAdd.{u_1, u_1, u_1} (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (@instHAdd.{u_1} (@ec80916_14547_1_67.{u_1} R inst (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) (ec80916_14547_1_72.{u_1} R inst)) f g

@[reducible] noncomputable def ec80916_14547_1_88.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_42.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_89.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_40.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_90.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → @Module.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (@Semiring.toAddCommMonoid.{u_1} R (ec80916_14547_1_40.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_45.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_91.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → @DistribSMul.{u_1, u_1} R R (@AddMonoid.toAddZeroClass.{u_1} R (@AddCommMonoid.toAddMonoid.{u_1} R (@NonUnitalNonAssocSemiring.toAddCommMonoid.{u_1} R (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{u_1} R (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{u_1} R (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{u_1} R (@CommRing.toNonUnitalCommRing.{u_1} R inst))))))) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_52.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_92.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → [inst_1 : AddCommMonoid.{u_1} R] → [@Module.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst)] → [@Module.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) inst_1] → Type u_1 :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ @ec80916_14547_1_67.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_93.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_37.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_94.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → Neg.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (@AddCommGroup.toAddCommMonoid.{u_1} R (ec80916_14547_1_41.{u_1} R inst)) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_71.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_95.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Mul.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_47.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_96.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → Zero.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_73.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_97.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → One.{u_1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_63.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_98.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → (x : Nat) → [self : OfNat.{u_1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) x] → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_65.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_99.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → Mul.{u_1} (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_62.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_100.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → Add.{u_1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_72.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_101 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec80916_14547_1_102.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_55.{u_1} R inst

@[reducible] noncomputable def ec80916_14547_1_106.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_87.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_107.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (@Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_86.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_108.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → @Module.End.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_78.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_109.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_82.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_111.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_57.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_113.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_66.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_114.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_68.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_116.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_43.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_76.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_119.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@LinearMap.{u_1, u_1, u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_40.{u_1} R inst) (ec80916_14547_1_48.{u_1} R inst) R R (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_42.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst) (ec80916_14547_1_45.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_75.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_120.{u_1} :
    (R : Type u_1) → CommRing.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec80916_14547_1_69.{u_1} R inst inst_1

@[reducible] noncomputable def ec80916_14547_1_129.{u_1} :
    (R : Type u_1) → (inst : CommRing.{u_1} R) → @Module.{u_1, u_1} R R (ec80916_14547_1_40.{u_1} R inst) (@Semiring.toAddCommMonoid.{u_1} R (ec80916_14547_1_40.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommRing.{u_1} R) ↦ ec80916_14547_1_90.{u_1} R inst

end Linear
end OAI.NumberTheory.Transcendence.Effective.Vector
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_AlgHom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective algebra homomorphisms

`AlgHom`: represented by the underlying function;
`AlgEquiv`: function and its inverse.

Rules as for linear maps etc.: give bundled maps in automation lemmas;
the coercion is automated from the bundled map.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]

instance repAlgHom [ERep A] [ERep B] : ERep (A →ₐ[R] B) :=
  .via fun f => ⇑f

instance repAlgEquiv [ERep A] [ERep B] : ERep (A ≃ₐ[R] B) :=
  .via fun f => (⇑f, ⇑f.symm)


end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

variable {s}

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 5)) (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 50) (instOfNatNat
    (nat_lit 50)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 6)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

/-! ## Global cable compatibility -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end


