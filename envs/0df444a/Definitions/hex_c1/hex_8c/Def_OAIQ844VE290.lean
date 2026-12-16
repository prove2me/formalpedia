-- Prove2me | Definitions.hex_c1.hex_8c.Def_OAIQ844VE290
-- name    : OAIQ844VE290
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:13:09.800726+00:00
-- url     : https://prove2.me/theorems/c18c37a1-c6c1-5c92-be57-a66f505a4762
-- title:
--   Definitions bundle OAIQ844VE290 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 478 declarations of OpenAI's Lean: 303 definitions and 175 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1002`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1072`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1222`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1291`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1313`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1482`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1700`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_240`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_246`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_264`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_265`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_272`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_284`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_324`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_334`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_355`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_358`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_385`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_390`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_404`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_410`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_416`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_427`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_437`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_439`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_441`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_457`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_474`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_477`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_485`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_497`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_503`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_514`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_532`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_536`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_539` and 263 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE274`, `OAIQ844VE275`, `OAIQ844VE276`, `OAIQ844VE277` and `OAIQ844VE283` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE300`, `OAIQ844VE301`, `OAIQ844VE302`, `OAIQ844VE303` and `OAIQ844VE305`.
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
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_b2.hex_7d.Def_OAIQ844VE274
import Definitions.hex_f6.hex_28.Def_OAIQ844VE275
import Definitions.hex_9d.hex_b4.Def_OAIQ844VE276
import Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
import Definitions.hex_b6.hex_9e.Def_OAIQ844VE283

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec97860_945_1_68 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_945_1_63

@[reducible] noncomputable def ec97860_945_1_72 :
    Nat :=
  Nat.mul (nat_lit 7) ec97860_945_1_63

@[reducible] noncomputable def ec97860_945_1_78 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec97860_945_1_68

@[reducible] noncomputable def ec97860_945_1_102 :
    Nat :=
  Nat.add ec97860_945_1_79 ec97860_945_1_72

@[reducible] noncomputable def ec97860_945_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_945_1_101

@[reducible] noncomputable def ec97860_945_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_101

@[reducible] noncomputable def ec97860_945_1_106 :
    Nat :=
  ec97860_945_1_105 (nat_lit 1)

@[reducible] noncomputable def ec97860_945_1_107 :
    Nat :=
  ec97860_945_1_104 (nat_lit 1)

@[reducible] noncomputable def ec97860_945_1_109 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13)) ec97860_945_1_102

@[reducible] noncomputable def ec97860_945_1_111 :
    Nat :=
  Nat.mul (nat_lit 16384) ec97860_945_1_107

@[reducible] noncomputable def ec97860_945_1_112 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_945_1_106

@[reducible] noncomputable def ec97860_945_1_113 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec97860_945_1_106

@[reducible] noncomputable def ec97860_945_1_114 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_0

@[reducible] noncomputable def ec97860_945_1_116 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_0

@[reducible] noncomputable def ec97860_945_1_117 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_20

@[reducible] noncomputable def ec97860_945_1_119 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_20

@[reducible] noncomputable def ec97860_945_1_120 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 648403272345185205743797199093759)) ec97860_945_1_112

@[reducible] noncomputable def ec97860_945_1_121 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_38

@[reducible] noncomputable def ec97860_945_1_122 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_38

@[reducible] noncomputable def ec97860_945_1_123 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_55

@[reducible] noncomputable def ec97860_945_1_124 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_55

theorem ec97860_945_1_125 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_945_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115

theorem ec97860_945_1_126 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115

theorem ec97860_945_1_128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115 ec97860_945_1_16 ec97860_945_1_115 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115

@[reducible] noncomputable def ec97860_945_1_129 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_64

@[reducible] noncomputable def ec97860_945_1_130 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_64

theorem ec97860_945_1_131 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118 ec97860_945_1_23 ec97860_945_1_118 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118

theorem ec97860_945_1_132 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118

theorem ec97860_945_1_133 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_945_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118

@[reducible] noncomputable def ec97860_945_1_135 :
    Nat :=
  Nat.mul (nat_lit 65536) ec97860_945_1_129

@[reducible] noncomputable def ec97860_945_1_136 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_69

theorem ec97860_945_1_137 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_945_1_134 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_945_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_945_1_134

@[reducible] noncomputable def ec97860_945_1_138 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_945_1_130

theorem ec97860_945_1_139 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_945_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_945_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_945_1_134

@[reducible] noncomputable def ec97860_945_1_140 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_69

@[reducible] noncomputable def ec97860_945_1_141 :
    Nat :=
  Nat.mul (nat_lit 65536) ec97860_945_1_136

@[reducible] noncomputable def ec97860_945_1_142 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_77

@[reducible] noncomputable def ec97860_945_1_143 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_77

@[reducible] noncomputable def ec97860_945_1_145 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_80

@[reducible] noncomputable def ec97860_945_1_146 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_80

@[reducible] noncomputable def ec97860_945_1_147 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_88

@[reducible] noncomputable def ec97860_945_1_148 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_88

@[reducible] noncomputable def ec97860_945_1_149 :
    Nat :=
  Nat.add ec97860_945_1_110 ec97860_945_1_78

@[reducible] noncomputable def ec97860_945_1_150 :
    Nat :=
  Nat.mul (nat_lit 65536) ec97860_945_1_145

@[reducible] noncomputable def ec97860_945_1_152 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_90

@[reducible] noncomputable def ec97860_945_1_153 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_90

@[reducible] noncomputable def ec97860_945_1_154 :
    Nat :=
  Nat.add ec97860_945_1_84 ec97860_945_1_109

@[reducible] noncomputable def ec97860_945_1_155 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_93

@[reducible] noncomputable def ec97860_945_1_156 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_93

@[reducible] noncomputable def ec97860_945_1_157 :
    Nat :=
  Nat.mul (nat_lit 65536) ec97860_945_1_153

@[reducible] noncomputable def ec97860_945_1_158 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_96

@[reducible] noncomputable def ec97860_945_1_159 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_96

@[reducible] noncomputable def ec97860_945_1_160 :
    Nat :=
  Nat.mul (nat_lit 65536) ec97860_945_1_159

@[reducible] noncomputable def ec97860_945_1_161 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_97

@[reducible] noncomputable def ec97860_945_1_162 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_97

@[reducible] noncomputable def ec97860_945_1_163 :
    Nat :=
  ec97860_945_1_105 ec97860_945_1_98

@[reducible] noncomputable def ec97860_945_1_164 :
    Nat :=
  ec97860_945_1_104 ec97860_945_1_98

@[reducible] noncomputable def ec97860_945_1_165 :
    Nat :=
  Nat.mul (nat_lit 65536) ec97860_945_1_164

@[reducible] noncomputable def ec97860_945_1_167 :
    Nat :=
  Nat.add ec97860_945_1_116 ec97860_945_1_113

@[reducible] noncomputable def ec97860_945_1_168 :
    Nat :=
  Nat.add ec97860_945_1_121 ec97860_945_1_113

theorem ec97860_945_1_170 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n)

theorem ec97860_945_1_171 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_945_1_48 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n)

theorem ec97860_945_1_172 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_48 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n)

theorem ec97860_945_1_173 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n) ec97860_945_1_48 (ec97860_945_1_166 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n)

theorem ec97860_945_1_174 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_169 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_169 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_945_1_169 n)

theorem ec97860_945_1_175 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_169 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_169 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_169 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_945_1_169 n)

theorem ec97860_945_1_176 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_169 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_169 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_945_1_169 n)

@[reducible] noncomputable def ec97860_945_1_177 :
    Nat :=
  Nat.add ec97860_945_1_122 ec97860_945_1_119

theorem ec97860_945_1_178 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_169 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_169 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_169 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_945_1_169 n)

theorem ec97860_945_1_179 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_169 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_169 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_169 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_945_1_169 n)

theorem ec97860_945_1_180 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_169 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_169 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_945_1_169 n)

@[reducible] noncomputable def ec97860_945_1_182 :
    Nat :=
  Nat.add ec97860_945_1_117 ec97860_945_1_124

@[reducible] noncomputable def ec97860_945_1_183 :
    Nat :=
  ec97860_945_1_5 ec97860_945_1_177

@[reducible] noncomputable def ec97860_945_1_184 :
    Nat :=
  ec97860_945_1_5 ec97860_945_1_182

@[reducible] noncomputable def ec97860_945_1_185 :
    Nat :=
  Nat.add ec97860_945_1_142 ec97860_945_1_113

@[reducible] noncomputable def ec97860_945_1_186 :
    Nat :=
  Nat.add ec97860_945_1_148 ec97860_945_1_113

@[reducible] noncomputable def ec97860_945_1_187 :
    Nat :=
  Nat.add ec97860_945_1_123 ec97860_945_1_138

@[reducible] noncomputable def ec97860_945_1_188 :
    Nat :=
  ec97860_945_1_5 ec97860_945_1_187

@[reducible] noncomputable def ec97860_945_1_189 :
    Nat :=
  Nat.add ec97860_945_1_156 ec97860_945_1_113

@[reducible] noncomputable def ec97860_945_1_190 :
    Nat :=
  Nat.add ec97860_945_1_143 ec97860_945_1_140

@[reducible] noncomputable def ec97860_945_1_191 :
    Nat :=
  Nat.add ec97860_945_1_111 ec97860_945_1_162

@[reducible] noncomputable def ec97860_945_1_192 :
    Nat :=
  Nat.add ec97860_945_1_162 ec97860_945_1_113

@[reducible] noncomputable def ec97860_945_1_194 :
    Nat :=
  ec97860_945_1_7 ec97860_945_1_190

@[reducible] noncomputable def ec97860_945_1_195 :
    Nat :=
  Nat.add ec97860_945_1_114 ec97860_945_1_163

@[reducible] noncomputable def ec97860_945_1_196 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39614081257132168796771975162)) ec97860_945_1_191

@[reducible] noncomputable def ec97860_945_1_197 :
    Nat :=
  ec97860_945_1_1 ec97860_945_1_195

@[reducible] noncomputable def ec97860_945_1_198 :
    Nat :=
  Nat.add ec97860_945_1_147 ec97860_945_1_146

@[reducible] noncomputable def ec97860_945_1_199 :
    Nat :=
  ec97860_945_1_9 ec97860_945_1_198

@[reducible] noncomputable def ec97860_945_1_200 :
    Nat :=
  Nat.add ec97860_945_1_155 ec97860_945_1_152

@[reducible] noncomputable def ec97860_945_1_201 :
    Nat :=
  ec97860_945_1_4 ec97860_945_1_200

@[reducible] noncomputable def ec97860_945_1_202 :
    Nat :=
  Nat.add ec97860_945_1_161 ec97860_945_1_158

@[reducible] noncomputable def ec97860_945_1_203 :
    Nat :=
  Nat.add ec97860_945_1_135 ec97860_945_1_167

theorem ec97860_945_1_204 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115 ec97860_945_1_2 ec97860_945_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115 ec97860_945_1_2 ec97860_945_1_87 ec97860_945_1_62 ec97860_945_1_128

@[reducible] noncomputable def ec97860_945_1_206 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39614081257132168796771975167)) ec97860_945_1_202

@[reducible] noncomputable def ec97860_945_1_207 :
    Nat :=
  ec97860_945_1_1 ec97860_945_1_203

@[reducible] noncomputable def ec97860_945_1_208 :
    Nat :=
  Nat.add ec97860_945_1_184 ec97860_945_1_120

@[reducible] noncomputable def ec97860_945_1_209 :
    Nat :=
  Nat.add ec97860_945_1_141 ec97860_945_1_168

theorem ec97860_945_1_210 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118 ec97860_945_1_8 ec97860_945_1_61 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118 ec97860_945_1_8 ec97860_945_1_91 ec97860_945_1_61 ec97860_945_1_131

@[reducible] noncomputable def ec97860_945_1_211 :
    Nat :=
  ec97860_945_1_5 ec97860_945_1_209

@[reducible] noncomputable def ec97860_945_1_212 :
    Nat :=
  Nat.add ec97860_945_1_150 ec97860_945_1_185

@[reducible] noncomputable def ec97860_945_1_213 :
    Nat :=
  ec97860_945_1_7 ec97860_945_1_212

@[reducible] noncomputable def ec97860_945_1_215 :
    Nat :=
  Nat.add ec97860_945_1_157 ec97860_945_1_186

@[reducible] noncomputable def ec97860_945_1_216 :
    Nat :=
  ec97860_945_1_9 ec97860_945_1_215

@[reducible] noncomputable def ec97860_945_1_217 :
    Nat :=
  Nat.add ec97860_945_1_160 ec97860_945_1_189

@[reducible] noncomputable def ec97860_945_1_218 :
    Nat :=
  ec97860_945_1_4 ec97860_945_1_217

@[reducible] noncomputable def ec97860_945_1_219 :
    Nat :=
  Nat.add ec97860_945_1_165 ec97860_945_1_192

@[reducible] noncomputable def ec97860_945_1_220 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec97860_945_1_219

@[reducible] noncomputable def ec97860_945_1_222 :
    Nat :=
  Nat.add ec97860_945_1_183 ec97860_945_1_188

@[reducible] noncomputable def ec97860_945_1_224 :
    Nat :=
  Nat.add ec97860_945_1_194 ec97860_945_1_199

theorem ec97860_945_1_225 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n) ec97860_945_1_36 ec97860_945_1_151 :=
  fun (n : Real) ↦ ec97860_945_1_170 n ec97860_945_1_36 (ec97860_945_1_13 n) ec97860_945_1_151 (ec97860_945_1_173 n)

@[reducible] noncomputable def ec97860_945_1_226 :
    Nat :=
  Nat.add ec97860_945_1_207 ec97860_945_1_196

@[reducible] noncomputable def ec97860_945_1_228 :
    Nat :=
  Nat.add ec97860_945_1_197 ec97860_945_1_211

@[reducible] noncomputable def ec97860_945_1_229 :
    Nat :=
  Nat.add ec97860_945_1_201 ec97860_945_1_206

@[reducible] noncomputable def ec97860_945_1_232 :
    Nat :=
  Nat.add ec97860_945_1_213 ec97860_945_1_216

@[reducible] noncomputable def ec97860_945_1_233 :
    Nat :=
  Nat.add ec97860_945_1_208 ec97860_945_1_222

@[reducible] noncomputable def ec97860_945_1_235 :
    Nat :=
  Nat.add ec97860_945_1_218 ec97860_945_1_220

theorem ec97860_945_1_236 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n) ec97860_945_1_18 ec97860_945_1_95 :=
  fun (n : Real) ↦ ec97860_945_1_170 n ec97860_945_1_18 ec97860_945_1_91 ec97860_945_1_95 (ec97860_945_1_225 n)

theorem ec97860_945_1_239 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_101 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n)

theorem ec97860_945_1_240 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_945_1_101 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n)

theorem ec97860_945_1_241 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n)

theorem ec97860_945_1_242 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_101 (ec97860_945_1_237 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n)

theorem ec97860_945_1_243 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_945_1_238 n)

theorem ec97860_945_1_244 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_945_1_238 n)

theorem ec97860_945_1_245 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_945_1_238 n)

theorem ec97860_945_1_246 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_945_1_238 n)

theorem ec97860_945_1_247 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_945_1_238 n)

theorem ec97860_945_1_248 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_945_1_238 n)

theorem ec97860_945_1_249 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_945_1_238 n)

@[reducible] noncomputable def ec97860_945_1_250 :
    Nat :=
  Nat.add ec97860_945_1_224 ec97860_945_1_229

theorem ec97860_945_1_251 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n) ec97860_945_1_12 ec97860_945_1_66 :=
  fun (n : Real) ↦ ec97860_945_1_170 n ec97860_945_1_12 ec97860_945_1_46 ec97860_945_1_66 (ec97860_945_1_236 n)

@[reducible] noncomputable def ec97860_945_1_252 :
    Nat :=
  Nat.add ec97860_945_1_228 ec97860_945_1_232

theorem ec97860_945_1_253 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n)) ec97860_945_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_48 (nat_lit 1)) :=
  fun (n : Real) ↦ ec97860_945_1_172 n (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1040)) (ec97860_945_1_251 n)

@[reducible] noncomputable def ec97860_945_1_254 :
    Nat :=
  Nat.add ec97860_945_1_235 ec97860_945_1_226

@[reducible] noncomputable def ec97860_945_1_255 :
    Nat :=
  Nat.add ec97860_945_1_233 ec97860_945_1_250

@[reducible] noncomputable def ec97860_945_1_256 :
    Nat :=
  Nat.add ec97860_945_1_252 ec97860_945_1_254

theorem ec97860_945_1_257 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_98 (ec97860_945_1_234 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_98 (ec97860_945_1_13 n) (ec97860_945_1_234 n) (ec97860_945_1_242 n)

theorem ec97860_945_1_258 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n)) (Real.exp n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_101 ec97860_945_1_97) :=
  fun (n : Real) ↦ ec97860_945_1_239 n ec97860_945_1_97 (Real.exp n) (ec97860_945_1_231 n) (ec97860_945_1_257 n)

theorem ec97860_945_1_259 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_97 (ec97860_945_1_231 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_97 (Real.exp n) (ec97860_945_1_231 n) (ec97860_945_1_257 n)

theorem ec97860_945_1_260 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_96 (ec97860_945_1_230 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_96 (ec97860_945_1_19 n) (ec97860_945_1_230 n) (ec97860_945_1_259 n)

theorem ec97860_945_1_261 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_93 (ec97860_945_1_227 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_93 (ec97860_945_1_6 n) (ec97860_945_1_227 n) (ec97860_945_1_260 n)

theorem ec97860_945_1_262 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_90 (ec97860_945_1_223 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_90 (ec97860_945_1_29 n) (ec97860_945_1_223 n) (ec97860_945_1_261 n)

theorem ec97860_945_1_263 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_88 (ec97860_945_1_221 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_88 (ec97860_945_1_15 n) (ec97860_945_1_221 n) (ec97860_945_1_262 n)

theorem ec97860_945_1_264 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_80 (ec97860_945_1_214 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_80 (ec97860_945_1_39 n) (ec97860_945_1_214 n) (ec97860_945_1_263 n)

theorem ec97860_945_1_265 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_77 (ec97860_945_1_205 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_77 (ec97860_945_1_21 n) (ec97860_945_1_205 n) (ec97860_945_1_264 n)

theorem ec97860_945_1_266 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_69 (ec97860_945_1_193 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_69 (ec97860_945_1_41 n) (ec97860_945_1_193 n) (ec97860_945_1_265 n)

theorem ec97860_945_1_267 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_64 (ec97860_945_1_181 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_64 (ec97860_945_1_3 n) (ec97860_945_1_181 n) (ec97860_945_1_266 n)

theorem ec97860_945_1_268 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_55 (ec97860_945_1_144 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_55 (ec97860_945_1_89 n) (ec97860_945_1_144 n) (ec97860_945_1_267 n)

theorem ec97860_945_1_269 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_38 (ec97860_945_1_108 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_38 (ec97860_945_1_31 n) (ec97860_945_1_108 n) (ec97860_945_1_268 n)

theorem ec97860_945_1_270 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_20 (ec97860_945_1_82 n) :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_20 (ec97860_945_1_51 n) (ec97860_945_1_82 n) (ec97860_945_1_269 n)

theorem ec97860_945_1_271 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) ec97860_945_1_0 ec97860_945_1_65 :=
  fun (n : Real) ↦ ec97860_945_1_241 n ec97860_945_1_0 n ec97860_945_1_65 (ec97860_945_1_270 n)

theorem ec97860_945_1_272 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n)) ec97860_945_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_101 (nat_lit 1)) :=
  fun (n : Real) ↦ ec97860_945_1_239 n (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2596465346753247938176445455728640)) (ec97860_945_1_271 n)

theorem ec97860_945_1_273 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec97860_945_1_26) (Nat.mul (nat_lit 1048576) ec97860_945_1_106) :=
  fun (n : Real) ↦ ec97860_945_1_246 n ec97860_945_1_26 ec97860_945_1_106 (nat_lit 1048576) (ec97860_945_1_272 n)

theorem ec97860_945_1_274 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 327679)) ec97860_945_1_195) Bool.false :=
  fun (n : Real) ↦ ec97860_945_1_243 n ec97860_945_1_195 Bool.false (nat_lit 327679) (ec97860_945_1_244 n n (ec97860_945_1_13 n) ec97860_945_1_114 ec97860_945_1_163 (ec97860_945_1_240 n ec97860_945_1_0 n ec97860_945_1_65 (ec97860_945_1_270 n)) (ec97860_945_1_239 n ec97860_945_1_98 (ec97860_945_1_13 n) (ec97860_945_1_234 n) (ec97860_945_1_242 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false n).2)

theorem ec97860_945_1_275 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_211 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_197 ec97860_945_1_211) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_197 ec97860_945_1_211 Bool.false Bool.true (ec97860_945_1_274 n)

theorem ec97860_945_1_276 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT ec97860_945_1_42 (Real.exp n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_111 ec97860_945_1_162) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_249 n ec97860_945_1_42 (Real.exp n) ec97860_945_1_111 ec97860_945_1_162 (ec97860_945_1_248 n ec97860_945_1_26 ec97860_945_1_107 (nat_lit 16384) (ec97860_945_1_240 n (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2596465346753247938176445455728640)) (ec97860_945_1_271 n))) (ec97860_945_1_258 n)

theorem ec97860_945_1_277 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp n) ec97860_945_1_43) (Nat.add ec97860_945_1_162 ec97860_945_1_113) :=
  fun (n : Real) ↦ ec97860_945_1_247 n (Real.exp n) ec97860_945_1_43 ec97860_945_1_162 ec97860_945_1_113 (ec97860_945_1_258 n) (ec97860_945_1_273 n)

theorem ec97860_945_1_278 :
    ∀ (n : Real), @Eq.{1} Real (ec97860_945_1_41 n) (ec97860_945_1_21 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_143 ec97860_945_1_140) Bool.false :=
  fun (n : Real) ↦ ec97860_945_1_244 n (ec97860_945_1_21 n) (ec97860_945_1_41 n) ec97860_945_1_143 ec97860_945_1_140 (ec97860_945_1_240 n ec97860_945_1_77 (ec97860_945_1_21 n) (ec97860_945_1_205 n) (ec97860_945_1_264 n)) (ec97860_945_1_239 n ec97860_945_1_69 (ec97860_945_1_41 n) (ec97860_945_1_193 n) (ec97860_945_1_265 n))

theorem ec97860_945_1_279 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_143 ec97860_945_1_140) Bool.false :=
  fun (n : Real) ↦ ec97860_945_1_278 n (ec97860_945_1_24 n).2

theorem ec97860_945_1_280 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 140737488355327)) ec97860_945_1_190) Bool.false :=
  fun (n : Real) ↦ ec97860_945_1_243 n ec97860_945_1_190 Bool.false (nat_lit 140737488355327) (ec97860_945_1_279 n)

theorem ec97860_945_1_281 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_6 n) ec97860_945_1_43) (Nat.add ec97860_945_1_156 ec97860_945_1_113) :=
  fun (n : Real) ↦ ec97860_945_1_247 n (ec97860_945_1_6 n) ec97860_945_1_43 ec97860_945_1_156 ec97860_945_1_113 (ec97860_945_1_239 n ec97860_945_1_93 (ec97860_945_1_6 n) (ec97860_945_1_227 n) (ec97860_945_1_260 n)) (ec97860_945_1_273 n)

theorem ec97860_945_1_282 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_199 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_194 ec97860_945_1_199) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_194 ec97860_945_1_199 Bool.false Bool.false (ec97860_945_1_280 n)

theorem ec97860_945_1_283 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_13 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp n) ec97860_945_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_165 ec97860_945_1_192) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_249 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_13 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp n) ec97860_945_1_43) ec97860_945_1_165 ec97860_945_1_192 (ec97860_945_1_248 n (ec97860_945_1_13 n) ec97860_945_1_164 (nat_lit 65536) (ec97860_945_1_240 n ec97860_945_1_98 (ec97860_945_1_13 n) (ec97860_945_1_234 n) (ec97860_945_1_242 n))) (ec97860_945_1_277 n)

theorem ec97860_945_1_284 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_165 ec97860_945_1_192) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_283 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (Real.exp n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false n).1))

theorem ec97860_945_1_285 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_15 n) ec97860_945_1_43) (Nat.add ec97860_945_1_148 ec97860_945_1_113) :=
  fun (n : Real) ↦ ec97860_945_1_247 n (ec97860_945_1_15 n) ec97860_945_1_43 ec97860_945_1_148 ec97860_945_1_113 (ec97860_945_1_239 n ec97860_945_1_88 (ec97860_945_1_15 n) (ec97860_945_1_221 n) (ec97860_945_1_262 n)) (ec97860_945_1_273 n)

theorem ec97860_945_1_286 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_201 ec97860_945_1_206) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_201 ec97860_945_1_206 Bool.false Bool.false (ec97860_945_1_243 n ec97860_945_1_200 Bool.false (nat_lit 604462909807314587353087) (ec97860_945_1_244 n (ec97860_945_1_6 n) (ec97860_945_1_29 n) ec97860_945_1_155 ec97860_945_1_152 (ec97860_945_1_240 n ec97860_945_1_93 (ec97860_945_1_6 n) (ec97860_945_1_227 n) (ec97860_945_1_260 n)) (ec97860_945_1_239 n ec97860_945_1_90 (ec97860_945_1_29 n) (ec97860_945_1_223 n) (ec97860_945_1_261 n)) (ec97860_945_1_14 n).2)) (ec97860_945_1_243 n ec97860_945_1_202 Bool.false (nat_lit 39614081257132168796771975167) (ec97860_945_1_244 n (Real.exp n) (ec97860_945_1_19 n) ec97860_945_1_161 ec97860_945_1_158 (ec97860_945_1_240 n ec97860_945_1_97 (Real.exp n) (ec97860_945_1_231 n) (ec97860_945_1_257 n)) (ec97860_945_1_239 n ec97860_945_1_96 (ec97860_945_1_19 n) (ec97860_945_1_230 n) (ec97860_945_1_259 n)) (ec97860_945_1_10 n).2))

theorem ec97860_945_1_287 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 4)) ec97860_945_1_219) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_243 n ec97860_945_1_219 Bool.true (nat_lit 4) (ec97860_945_1_284 n)

theorem ec97860_945_1_288 :
    ∀ (n : Real), @Eq.{1} Real (ec97860_945_1_89 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec97860_945_1_3 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_123 ec97860_945_1_138) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec97860_945_1_238 n) (ec97860_945_1_89 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec97860_945_1_3 n)) ec97860_945_1_123 ec97860_945_1_138 (ec97860_945_1_240 n ec97860_945_1_55 (ec97860_945_1_89 n) (ec97860_945_1_144 n) (ec97860_945_1_267 n)) (ec97860_945_1_246 n (ec97860_945_1_3 n) ec97860_945_1_130 (nat_lit 10) (ec97860_945_1_239 n ec97860_945_1_64 (ec97860_945_1_3 n) (ec97860_945_1_181 n) (ec97860_945_1_266 n)))

theorem ec97860_945_1_289 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_123 ec97860_945_1_138) Bool.false :=
  fun (n : Real) ↦ ec97860_945_1_288 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false n ec97860_945_1_17 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec97860_945_1_290 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 2147483647)) ec97860_945_1_187) Bool.false :=
  fun (n : Real) ↦ ec97860_945_1_243 n ec97860_945_1_187 Bool.false (nat_lit 2147483647) (ec97860_945_1_289 n)

theorem ec97860_945_1_291 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_21 n) ec97860_945_1_43) (Nat.add ec97860_945_1_142 ec97860_945_1_113) :=
  fun (n : Real) ↦ ec97860_945_1_247 n (ec97860_945_1_21 n) ec97860_945_1_43 ec97860_945_1_142 ec97860_945_1_113 (ec97860_945_1_239 n ec97860_945_1_77 (ec97860_945_1_21 n) (ec97860_945_1_205 n) (ec97860_945_1_264 n)) (ec97860_945_1_273 n)

theorem ec97860_945_1_292 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (ec97860_945_1_51 n) (ec97860_945_1_89 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_117 ec97860_945_1_124) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_249 n (ec97860_945_1_51 n) (ec97860_945_1_89 n) ec97860_945_1_117 ec97860_945_1_124 (ec97860_945_1_240 n ec97860_945_1_20 (ec97860_945_1_51 n) (ec97860_945_1_82 n) (ec97860_945_1_269 n)) (ec97860_945_1_239 n ec97860_945_1_55 (ec97860_945_1_89 n) (ec97860_945_1_144 n) (ec97860_945_1_267 n))

theorem ec97860_945_1_293 :
    ∀ (n : Real), @Eq.{1} Real (ec97860_945_1_51 n) (ec97860_945_1_31 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_122 ec97860_945_1_119) Bool.false :=
  fun (n : Real) ↦ ec97860_945_1_244 n (ec97860_945_1_31 n) (ec97860_945_1_51 n) ec97860_945_1_122 ec97860_945_1_119 (ec97860_945_1_240 n ec97860_945_1_38 (ec97860_945_1_31 n) (ec97860_945_1_108 n) (ec97860_945_1_268 n)) (ec97860_945_1_239 n ec97860_945_1_20 (ec97860_945_1_51 n) (ec97860_945_1_82 n) (ec97860_945_1_269 n))

theorem ec97860_945_1_294 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_122 ec97860_945_1_119) Bool.false :=
  fun (n : Real) ↦ ec97860_945_1_293 n (ec97860_945_1_40 n).2

theorem ec97860_945_1_295 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 2147483647)) ec97860_945_1_177) Bool.false :=
  fun (n : Real) ↦ ec97860_945_1_243 n ec97860_945_1_177 Bool.false (nat_lit 2147483647) (ec97860_945_1_294 n)

theorem ec97860_945_1_296 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_19 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_6 n) ec97860_945_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_160 ec97860_945_1_189) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_249 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_19 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_6 n) ec97860_945_1_43) ec97860_945_1_160 ec97860_945_1_189 (ec97860_945_1_248 n (ec97860_945_1_19 n) ec97860_945_1_159 (nat_lit 65536) (ec97860_945_1_240 n ec97860_945_1_96 (ec97860_945_1_19 n) (ec97860_945_1_230 n) (ec97860_945_1_259 n))) (ec97860_945_1_281 n)

theorem ec97860_945_1_297 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_160 ec97860_945_1_189) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_296 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec97860_945_1_6 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_945_1_6 n) (ec97860_945_1_10 n).1))

theorem ec97860_945_1_298 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_188 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_183 ec97860_945_1_188) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_183 ec97860_945_1_188 Bool.false Bool.false (ec97860_945_1_295 n)

theorem ec97860_945_1_299 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 604462909807314587353087)) ec97860_945_1_217) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_243 n ec97860_945_1_217 Bool.true (nat_lit 604462909807314587353087) (ec97860_945_1_297 n)

theorem ec97860_945_1_300 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_31 n) ec97860_945_1_43) (Nat.add ec97860_945_1_121 ec97860_945_1_113) :=
  fun (n : Real) ↦ ec97860_945_1_247 n (ec97860_945_1_31 n) ec97860_945_1_43 ec97860_945_1_121 ec97860_945_1_113 (ec97860_945_1_239 n ec97860_945_1_38 (ec97860_945_1_31 n) (ec97860_945_1_108 n) (ec97860_945_1_268 n)) (ec97860_945_1_273 n)

theorem ec97860_945_1_301 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_220 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_218 ec97860_945_1_220) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_218 ec97860_945_1_220 Bool.true Bool.true (ec97860_945_1_299 n)

theorem ec97860_945_1_302 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_945_1_238 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec97860_945_1_43) (Nat.add ec97860_945_1_116 ec97860_945_1_113) :=
  fun (n : Real) ↦ ec97860_945_1_247 n n ec97860_945_1_43 ec97860_945_1_116 ec97860_945_1_113 (ec97860_945_1_239 n ec97860_945_1_0 n ec97860_945_1_65 (ec97860_945_1_270 n)) (ec97860_945_1_273 n)

theorem ec97860_945_1_303 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_29 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_15 n) ec97860_945_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_157 ec97860_945_1_186) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_249 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_29 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_15 n) ec97860_945_1_43) ec97860_945_1_157 ec97860_945_1_186 (ec97860_945_1_248 n (ec97860_945_1_29 n) ec97860_945_1_153 (nat_lit 65536) (ec97860_945_1_240 n ec97860_945_1_90 (ec97860_945_1_29 n) (ec97860_945_1_223 n) (ec97860_945_1_261 n))) (ec97860_945_1_285 n)

theorem ec97860_945_1_304 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_157 ec97860_945_1_186) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_303 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec97860_945_1_15 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_945_1_15 n) (ec97860_945_1_14 n).1))

theorem ec97860_945_1_305 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_111 ec97860_945_1_162) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec97860_945_1_276 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (Real.exp n) ec97860_945_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (Real.exp n) ec97860_945_1_42) (ec97860_945_1_13 n) ec97860_945_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 14) (Real.exp n) ec97860_945_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false n).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n) (Nat.add ec97860_945_1_154 ec97860_945_1_149) ec97860_945_1_103 (ec97860_945_1_13 n) (Nat.add ec97860_945_1_71 ec97860_945_1_83) (ec97860_945_1_57 ec97860_945_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_945_1_169 n) ec97860_945_1_46 ec97860_945_1_92 ec97860_945_1_71 ec97860_945_1_83 (ec97860_945_1_172 n ec97860_945_1_12 ec97860_945_1_46 ec97860_945_1_66 (ec97860_945_1_236 n)) (ec97860_945_1_174 n ec97860_945_1_91 ec97860_945_1_75 (nat_lit 14) (ec97860_945_1_172 n ec97860_945_1_18 ec97860_945_1_91 ec97860_945_1_95 (ec97860_945_1_225 n)))) (ec97860_945_1_171 n ec97860_945_1_36 (ec97860_945_1_13 n) ec97860_945_1_151 (ec97860_945_1_173 n)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec97860_945_1_175 n ec97860_945_1_154 ec97860_945_1_149 Bool.true Bool.true (ec97860_945_1_175 n ec97860_945_1_84 ec97860_945_1_109 Bool.false Bool.true (ec97860_945_1_176 n ec97860_945_1_76 Bool.false (nat_lit 9) (ec97860_945_1_178 n ec97860_945_1_46 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_945_1_70 (nat_lit 0) (ec97860_945_1_171 n ec97860_945_1_12 ec97860_945_1_46 ec97860_945_1_66 (ec97860_945_1_236 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec97860_945_1_169 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec97860_945_1_46 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec97860_945_1_176 n ec97860_945_1_102 Bool.true (nat_lit 13) (ec97860_945_1_179 n ec97860_945_1_94 ec97860_945_1_45 ec97860_945_1_79 ec97860_945_1_72 (ec97860_945_1_180 n ec97860_945_1_91 ec97860_945_1_74 (nat_lit 10) (ec97860_945_1_171 n ec97860_945_1_18 ec97860_945_1_91 ec97860_945_1_95 (ec97860_945_1_225 n))) (ec97860_945_1_174 n ec97860_945_1_26 ec97860_945_1_63 (nat_lit 7) (ec97860_945_1_253 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118 (Nat.add ec97860_945_1_60 ec97860_945_1_49) ec97860_945_1_94 ec97860_945_1_45 (Nat.mul (nat_lit 10) ec97860_945_1_53) (Nat.mul (nat_lit 7) ec97860_945_1_35) (ec97860_945_1_137 ec97860_945_1_91 ec97860_945_1_53 (nat_lit 10) (ec97860_945_1_132 ec97860_945_1_8 ec97860_945_1_91 ec97860_945_1_61 ec97860_945_1_131)) (ec97860_945_1_139 ec97860_945_1_26 ec97860_945_1_35 (nat_lit 7) (ec97860_945_1_133 (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec97860_945_1_210)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec97860_945_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec97860_945_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec97860_945_1_26) ec97860_945_1_60 ec97860_945_1_49 (ec97860_945_1_139 ec97860_945_1_91 ec97860_945_1_47 (nat_lit 100) (ec97860_945_1_133 ec97860_945_1_8 ec97860_945_1_91 ec97860_945_1_61 ec97860_945_1_131)) (ec97860_945_1_137 ec97860_945_1_26 ec97860_945_1_37 (nat_lit 70) (ec97860_945_1_132 (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec97860_945_1_210)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec97860_945_1_175 n ec97860_945_1_110 ec97860_945_1_78 Bool.false Bool.true (ec97860_945_1_176 n ec97860_945_1_99 Bool.false (nat_lit 9) (ec97860_945_1_178 n ec97860_945_1_44 (ec97860_945_1_13 n) ec97860_945_1_73 ec97860_945_1_81 (ec97860_945_1_180 n ec97860_945_1_26 ec97860_945_1_59 (nat_lit 10) (ec97860_945_1_171 n (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1040)) (ec97860_945_1_251 n))) (ec97860_945_1_172 n ec97860_945_1_36 (ec97860_945_1_13 n) ec97860_945_1_151 (ec97860_945_1_173 n)) (ec97860_945_1_56 n (ec97860_945_1_13 n) (ec97860_945_1_56 ec97860_945_1_87 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec97860_945_1_87 ec97860_945_1_44 ec97860_945_1_100) hn) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec97860_945_1_13 n) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false n).2)))) (ec97860_945_1_176 n ec97860_945_1_68 Bool.true (nat_lit 1) (ec97860_945_1_179 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_945_1_26 (nat_lit 0) ec97860_945_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_945_1_169 n)) (ec97860_945_1_253 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

theorem ec97860_945_1_306 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 39614081257132168796771975162)) ec97860_945_1_191) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec97860_945_1_243 n ec97860_945_1_191 Bool.true (nat_lit 39614081257132168796771975162) (ec97860_945_1_305 n hn)

theorem ec97860_945_1_307 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 9223372036854775807)) ec97860_945_1_215) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_243 n ec97860_945_1_215 Bool.true (nat_lit 9223372036854775807) (ec97860_945_1_304 n)

theorem ec97860_945_1_308 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_39 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_21 n) ec97860_945_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_150 ec97860_945_1_185) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_249 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_39 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_21 n) ec97860_945_1_43) ec97860_945_1_150 ec97860_945_1_185 (ec97860_945_1_248 n (ec97860_945_1_39 n) ec97860_945_1_145 (nat_lit 65536) (ec97860_945_1_240 n ec97860_945_1_80 (ec97860_945_1_39 n) (ec97860_945_1_214 n) (ec97860_945_1_263 n))) (ec97860_945_1_291 n)

theorem ec97860_945_1_309 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_150 ec97860_945_1_185) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_308 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec97860_945_1_21 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_945_1_21 n) (ec97860_945_1_22 n).1))

theorem ec97860_945_1_310 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 140737488355327)) ec97860_945_1_212) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_243 n ec97860_945_1_212 Bool.true (nat_lit 140737488355327) (ec97860_945_1_309 n)

theorem ec97860_945_1_311 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_216 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_213 ec97860_945_1_216) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_213 ec97860_945_1_216 Bool.true Bool.true (ec97860_945_1_310 n)

theorem ec97860_945_1_312 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_194 ec97860_945_1_199) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec97860_945_1_282 n (ec97860_945_1_243 n ec97860_945_1_198 Bool.false (nat_lit 9223372036854775807) (ec97860_945_1_244 n (ec97860_945_1_15 n) (ec97860_945_1_39 n) ec97860_945_1_147 ec97860_945_1_146 (ec97860_945_1_240 n ec97860_945_1_88 (ec97860_945_1_15 n) (ec97860_945_1_221 n) (ec97860_945_1_262 n)) (ec97860_945_1_239 n ec97860_945_1_80 (ec97860_945_1_39 n) (ec97860_945_1_214 n) (ec97860_945_1_263 n)) (ec97860_945_1_22 n).2))

theorem ec97860_945_1_313 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_41 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_31 n) ec97860_945_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_141 ec97860_945_1_168) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_249 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_41 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_945_1_31 n) ec97860_945_1_43) ec97860_945_1_141 ec97860_945_1_168 (ec97860_945_1_248 n (ec97860_945_1_41 n) ec97860_945_1_136 (nat_lit 65536) (ec97860_945_1_240 n ec97860_945_1_69 (ec97860_945_1_41 n) (ec97860_945_1_193 n) (ec97860_945_1_265 n))) (ec97860_945_1_300 n)

theorem ec97860_945_1_314 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_141 ec97860_945_1_168) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_313 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec97860_945_1_31 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_945_1_31 n) (ec97860_945_1_24 n).1))

theorem ec97860_945_1_315 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_224 ec97860_945_1_229) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_224 ec97860_945_1_229 Bool.false Bool.false (ec97860_945_1_312 n)

theorem ec97860_945_1_316 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 2147483647)) ec97860_945_1_209) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_243 n ec97860_945_1_209 Bool.true (nat_lit 2147483647) (ec97860_945_1_314 n)

theorem ec97860_945_1_317 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_3 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec97860_945_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_135 ec97860_945_1_167) Bool.true :=
  fun (n : Real) ↦ ec97860_945_1_249 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_945_1_3 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec97860_945_1_43) ec97860_945_1_135 ec97860_945_1_167 (ec97860_945_1_248 n (ec97860_945_1_3 n) ec97860_945_1_129 (nat_lit 65536) (ec97860_945_1_240 n ec97860_945_1_64 (ec97860_945_1_3 n) (ec97860_945_1_181 n) (ec97860_945_1_266 n))) (ec97860_945_1_302 n)

theorem ec97860_945_1_318 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_135 ec97860_945_1_167) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec97860_945_1_317 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false n).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_945_1_87 n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115 (Nat.add ec97860_945_1_67 ec97860_945_1_86) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_945_1_87 (nat_lit 0) (ec97860_945_1_30 ec97860_945_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec97860_945_1_127) (ec97860_945_1_125 ec97860_945_1_2 ec97860_945_1_87 ec97860_945_1_62 ec97860_945_1_128) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_945_1_127 ec97860_945_1_67 ec97860_945_1_86 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_945_1_127 ec97860_945_1_52 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec97860_945_1_127 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_945_1_26 (nat_lit 0) ec97860_945_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec97860_945_1_127) (ec97860_945_1_126 (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec97860_945_1_204) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec97860_945_1_127 ec97860_945_1_44 ec97860_945_1_87 ec97860_945_1_54 ec97860_945_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_945_1_127 ec97860_945_1_26 ec97860_945_1_34 (nat_lit 10) (ec97860_945_1_125 (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec97860_945_1_204)) (ec97860_945_1_126 ec97860_945_1_2 ec97860_945_1_87 ec97860_945_1_62 ec97860_945_1_128) ec97860_945_1_100))) hn)))

theorem ec97860_945_1_319 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.mul (Nat.succ (nat_lit 327679)) ec97860_945_1_203) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec97860_945_1_243 n ec97860_945_1_203 Bool.true (nat_lit 327679) (ec97860_945_1_318 n hn)

theorem ec97860_945_1_320 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_196 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_207 ec97860_945_1_196) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec97860_945_1_245 n ec97860_945_1_207 ec97860_945_1_196 Bool.true Bool.true (ec97860_945_1_319 n hn)

theorem ec97860_945_1_321 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_183 ec97860_945_1_188) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec97860_945_1_298 n (ec97860_945_1_290 n)

theorem ec97860_945_1_322 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_218 ec97860_945_1_220) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_301 n (ec97860_945_1_287 n)

theorem ec97860_945_1_323 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_226 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_235 ec97860_945_1_226) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_235 ec97860_945_1_226 Bool.true Bool.true (ec97860_945_1_322 n)

theorem ec97860_945_1_324 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_197 ec97860_945_1_211) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_275 n (ec97860_945_1_316 n)

theorem ec97860_945_1_325 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_232 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_228 ec97860_945_1_232) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_228 ec97860_945_1_232 Bool.true Bool.true (ec97860_945_1_324 n)

theorem ec97860_945_1_326 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_224 ec97860_945_1_229) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec97860_945_1_315 n (ec97860_945_1_286 n)

theorem ec97860_945_1_327 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_213 ec97860_945_1_216) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_311 n (ec97860_945_1_307 n)

theorem ec97860_945_1_328 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_207 ec97860_945_1_196) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec97860_945_1_320 n hn (ec97860_945_1_306 n hn)

theorem ec97860_945_1_329 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_228 ec97860_945_1_232) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_325 n (ec97860_945_1_327 n)

theorem ec97860_945_1_330 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) ec97860_945_1_254 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_252 ec97860_945_1_254) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec97860_945_1_245 n ec97860_945_1_252 ec97860_945_1_254 Bool.true Bool.true (ec97860_945_1_329 n)

theorem ec97860_945_1_331 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_235 ec97860_945_1_226) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec97860_945_1_323 n (ec97860_945_1_328 n hn)

theorem ec97860_945_1_332 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_945_1_238 n) (Nat.add ec97860_945_1_252 ec97860_945_1_254) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec97860_945_1_330 n (ec97860_945_1_331 n hn)

theorem ec97860_945_1_333 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → Not (@LE.le.{0} Real Real.instLE (ec97860_945_1_85 n) (ec97860_945_1_32 n)) → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (h : Not (@LE.le.{0} Real Real.instLE (ec97860_945_1_85 n) (ec97860_945_1_32 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n) (Nat.add ec97860_945_1_255 ec97860_945_1_256) (ec97860_945_1_245 n ec97860_945_1_255 ec97860_945_1_256 Bool.true Bool.true (ec97860_945_1_245 n ec97860_945_1_233 ec97860_945_1_250 Bool.true Bool.false (ec97860_945_1_245 n ec97860_945_1_208 ec97860_945_1_222 Bool.true Bool.false (ec97860_945_1_245 n ec97860_945_1_184 ec97860_945_1_120 Bool.true Bool.true (ec97860_945_1_243 n ec97860_945_1_182 Bool.true (nat_lit 2147483647) (ec97860_945_1_292 n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec97860_945_1_32 n) (ec97860_945_1_85 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec97860_945_1_85 n) (ec97860_945_1_32 n) h) (ec97860_945_1_40 n).1))) (ec97860_945_1_243 n ec97860_945_1_112 Bool.true (nat_lit 648403272345185205743797199093759) (ec97860_945_1_249 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_945_1_26 (nat_lit 0) ec97860_945_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_945_1_238 n)) (ec97860_945_1_272 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec97860_945_1_321 n)) (ec97860_945_1_326 n)) (ec97860_945_1_332 n hn)) (@Eq.refl.{1} Bool Bool.true)

theorem ec97860_945_1_334 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (ec97860_945_1_85 n) (ec97860_945_1_32 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec97860_945_1_85 n) (ec97860_945_1_32 n)) (ec97860_945_1_333 n hn)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma long (hn : 10 ≤ n) : n ^ 10 ≤ exp^[6] n := by
  exact (@id (@LE.le Real Real.instLE (ec97860_945_1_85 n) (@Nat.iterate Real Real.exp (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n)) (ec97860_945_1_334 n hn))

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_240 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_219

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_246 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_227

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_216

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_264 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_201

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_265 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_219

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_272 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_216

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_284 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_227

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_288 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_201

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_324 :
    Nat :=
  ec97860_2686_1_264 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_334 :
    Nat :=
  ec97860_2686_1_288 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_351 :
    Nat :=
  ec97860_2686_1_265 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_355 :
    Nat :=
  ec97860_2686_1_246 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_358 :
    Nat :=
  ec97860_2686_1_254 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_385 :
    Nat :=
  ec97860_2686_1_272 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_390 :
    Nat :=
  ec97860_2686_1_240 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_404 :
    Nat :=
  ec97860_2686_1_284 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_410 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_321

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_416 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_321

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_427 :
    Nat :=
  ec97860_2686_1_410 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_437 :
    Nat :=
  Nat.mul (nat_lit 4255) ec97860_2686_1_351

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_439 :
    Nat :=
  Nat.mul (nat_lit 4255) ec97860_2686_1_334

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_441 :
    Nat :=
  ec97860_2686_1_272 ec97860_2686_1_36

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_457 :
    Nat :=
  ec97860_2686_1_288 ec97860_2686_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_474 :
    Nat :=
  Nat.mul (nat_lit 10625) ec97860_2686_1_390

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_477 :
    Nat :=
  Nat.mul (nat_lit 595) ec97860_2686_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_485 :
    Nat :=
  ec97860_2686_1_416 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_497 :
    Nat :=
  ec97860_2686_1_254 ec97860_2686_1_36

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_503 :
    Nat :=
  ec97860_2686_1_284 ec97860_2686_1_65

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_514 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_351

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_532 :
    Nat :=
  ec97860_2686_1_246 ec97860_2686_1_65

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_536 :
    Nat :=
  ec97860_2686_1_265 ec97860_2686_1_67

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_539 :
    Nat :=
  ec97860_2686_1_264 ec97860_2686_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_549 :
    Nat :=
  ec97860_2686_1_240 ec97860_2686_1_67

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_568 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_539

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_572 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_441

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_578 :
    Nat :=
  ec97860_2686_1_264 ec97860_2686_1_144

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_582 :
    Nat :=
  ec97860_2686_1_288 ec97860_2686_1_144

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_583 :
    Nat :=
  ec97860_2686_1_265 ec97860_2686_1_154

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_585 :
    Nat :=
  ec97860_2686_1_416 ec97860_2686_1_46

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_586 :
    Nat :=
  ec97860_2686_1_410 ec97860_2686_1_46

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_597 :
    Nat :=
  ec97860_2686_1_284 ec97860_2686_1_114

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_598 :
    Nat :=
  ec97860_2686_1_240 ec97860_2686_1_154

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_604 :
    Nat :=
  ec97860_2686_1_254 ec97860_2686_1_97

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_606 :
    Nat :=
  Nat.mul (nat_lit 16) ec97860_2686_1_536

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_614 :
    Nat :=
  ec97860_2686_1_272 ec97860_2686_1_97

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_616 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_2686_1_497

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_618 :
    Nat :=
  Nat.mul (nat_lit 2975) ec97860_2686_1_427

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_622 :
    Nat :=
  ec97860_2686_1_246 ec97860_2686_1_114

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_633 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_503

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_648 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1291919)) ec97860_2686_1_514

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_658 :
    Nat :=
  ec97860_2686_1_410 ec97860_2686_1_119

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_687 :
    Nat :=
  Nat.mul (nat_lit 595) ec97860_2686_1_622

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_693 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_598

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_703 :
    Nat :=
  ec97860_2686_1_416 ec97860_2686_1_119

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_716 :
    Nat :=
  ec97860_2686_1_410 ec97860_2686_1_200

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_725 :
    Nat :=
  ec97860_2686_1_416 ec97860_2686_1_200

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_733 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_2686_1_658

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_753 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_725

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_827 :
    Nat :=
  Nat.add ec97860_2686_1_597 ec97860_2686_1_355

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_861 :
    Nat :=
  Nat.add ec97860_2686_1_549 ec97860_2686_1_583

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_867 :
    Nat :=
  Nat.add ec97860_2686_1_474 ec97860_2686_1_606

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_873 :
    Nat :=
  Nat.add ec97860_2686_1_578 ec97860_2686_1_457

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_875 :
    Nat :=
  Nat.add ec97860_2686_1_572 ec97860_2686_1_477

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_887 :
    Nat :=
  Nat.add ec97860_2686_1_568 ec97860_2686_1_439

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_892 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec97860_2686_1_827

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_902 :
    Nat :=
  Nat.add ec97860_2686_1_614 ec97860_2686_1_616

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_907 :
    Nat :=
  Nat.add ec97860_2686_1_693 ec97860_2686_1_437

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_933 :
    Nat :=
  Nat.add ec97860_2686_1_703 ec97860_2686_1_427

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_947 :
    Nat :=
  ec97860_2686_1_19 ec97860_2686_1_875

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_949 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_867

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_953 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec97860_2686_1_861

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_954 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_967 :
    Nat :=
  Nat.add ec97860_2686_1_633 ec97860_2686_1_687

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_990 :
    Nat :=
  ec97860_2686_1_35 ec97860_2686_1_902

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_999 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec97860_2686_1_933

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1002 :
    Nat :=
  ec97860_2686_1_77 ec97860_2686_1_907

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1072 :
    Nat :=
  Nat.add ec97860_2686_1_753 ec97860_2686_1_618

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1104 :
    Nat :=
  Nat.add ec97860_2686_1_733 ec97860_2686_1_716

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1177 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1181 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_216 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1182 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016 ec97860_2686_1_216 ec97860_2686_1_1016 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1185 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_216 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1196 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1180 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1180 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1180

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1202 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1180 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1180 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1180

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1207 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1180 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1180 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1180

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1222 :
    Nat :=
  Nat.add ec97860_2686_1_648 ec97860_2686_1_953

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1291 :
    Nat :=
  Nat.add ec97860_2686_1_585 ec97860_2686_1_1104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1313 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1291

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1333 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234 ec97860_2686_1_321 ec97860_2686_1_1234 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1345 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_321 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1347 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1360 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_321 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1374 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1354 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1354 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1354

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1376 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1349 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1349 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1349

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1378 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1349 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1349 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1349

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1379 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1365 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1365 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1365

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1380 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1354 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1354 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1354

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1386 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1349 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1349 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1349 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1349

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1388 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1365 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1365 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1365 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1365

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1389 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1365 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1365 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1365

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1390 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1354

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1392 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1365 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1365 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1365

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1396 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1349 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1349 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1349 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1349

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1403 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1365 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1365 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1365 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1365

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1407 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1349 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1349 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1349

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1408 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1354 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1354 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1354 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1354

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1419 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1354 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1354

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1425 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1426 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281 ec97860_2686_1_227 ec97860_2686_1_1281 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1428 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1437 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1463 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1433 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1433

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1468 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1433 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1433 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1433

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1469 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1448 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1448 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1448 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1448

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1470 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1448 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1448 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1448

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1472 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1433

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1477 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1448 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1448 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1448

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1482 :
    Nat :=
  Nat.add ec97860_2686_1_1002 ec97860_2686_1_949

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1524 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_201 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1526 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1527 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_201 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1530 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328 ec97860_2686_1_201 ec97860_2686_1_1328 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1531 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1529 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1529 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1529

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1533 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1529 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec97860_2686_1_1529 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1529

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1681 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_219 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1684 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_219 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1686 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1688 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1690 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.add k l) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1685 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1692 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1685 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1695 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1685 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1696 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1685 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1698 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1685 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1699 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1685 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1700 :
    Nat :=
  Nat.add ec97860_2686_1_1072 ec97860_2686_1_1313

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1765 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016 ec97860_2686_1_97 ec97860_2686_1_773 :=
  ec97860_2686_1_1177 ec97860_2686_1_97 ec97860_2686_1_96 ec97860_2686_1_773 ec97860_2686_1_1182

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1835 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234 ec97860_2686_1_200 ec97860_2686_1_1028 :=
  ec97860_2686_1_1347 ec97860_2686_1_200 ec97860_2686_1_96 ec97860_2686_1_1028 ec97860_2686_1_1333

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1859 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281 ec97860_2686_1_114 ec97860_2686_1_777 :=
  ec97860_2686_1_1437 ec97860_2686_1_114 ec97860_2686_1_783 ec97860_2686_1_777 ec97860_2686_1_1426

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1866 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016 ec97860_2686_1_36 ec97860_2686_1_540 :=
  ec97860_2686_1_1177 ec97860_2686_1_36 ec97860_2686_1_83 ec97860_2686_1_540 ec97860_2686_1_1765

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1883 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328 ec97860_2686_1_144 ec97860_2686_1_775 :=
  ec97860_2686_1_1526 ec97860_2686_1_144 ec97860_2686_1_901 ec97860_2686_1_775 ec97860_2686_1_1530

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1918 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281 ec97860_2686_1_65 ec97860_2686_1_513 :=
  ec97860_2686_1_1437 ec97860_2686_1_65 ec97860_2686_1_83 ec97860_2686_1_513 ec97860_2686_1_1859

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1922 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234 ec97860_2686_1_119 ec97860_2686_1_768 :=
  ec97860_2686_1_1347 ec97860_2686_1_119 ec97860_2686_1_85 ec97860_2686_1_768 ec97860_2686_1_1835

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1948 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328 ec97860_2686_1_8 ec97860_2686_1_472 :=
  ec97860_2686_1_1526 ec97860_2686_1_8 ec97860_2686_1_87 ec97860_2686_1_472 ec97860_2686_1_1883

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2010 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234 ec97860_2686_1_46 ec97860_2686_1_458 :=
  ec97860_2686_1_1347 ec97860_2686_1_46 ec97860_2686_1_87 ec97860_2686_1_458 ec97860_2686_1_1922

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
@[reducible] noncomputable def ec27162_8072_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84

omit g in
@[reducible] noncomputable def ec27162_8072_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_76

omit g in
@[reducible] noncomputable def ec27162_8072_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) ec27162_8072_1_13

omit g in
@[reducible] noncomputable def ec27162_8072_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000044) ec27162_8072_1_54

omit g in
@[reducible] noncomputable def ec27162_8072_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_21

omit g in
@[reducible] noncomputable def ec27162_8072_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) ec27162_8072_1_30

omit g in
@[reducible] noncomputable def ec27162_8072_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_10

omit g in
@[reducible] noncomputable def ec27162_8072_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73

omit g in
@[reducible] noncomputable def ec27162_8072_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36

omit g in
@[reducible] noncomputable def ec27162_8072_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) ec27162_8072_1_18

omit g in
@[reducible] noncomputable def ec27162_8072_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) ec27162_8072_1_94

omit g in
@[reducible] noncomputable def ec27162_8072_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_5

omit g in
@[reducible] noncomputable def ec27162_8072_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) ec27162_8072_1_120

omit g in
@[reducible] noncomputable def ec27162_8072_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_8072_1_23

omit g in
@[reducible] noncomputable def ec27162_8072_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6

omit g in
@[reducible] noncomputable def ec27162_8072_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) ec27162_8072_1_17

omit g in
@[reducible] noncomputable def ec27162_8072_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) ec27162_8072_1_90

omit g in
@[reducible] noncomputable def ec27162_8072_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_216

omit g in
@[reducible] noncomputable def ec27162_8072_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206

omit g in
@[reducible] noncomputable def ec27162_8072_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185

omit g in
@[reducible] noncomputable def ec27162_8072_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) ec27162_8072_1_209

omit g in
@[reducible] noncomputable def ec27162_8072_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) ec27162_8072_1_177

omit g in
@[reducible] noncomputable def ec27162_8072_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201

omit g in
@[reducible] noncomputable def ec27162_8072_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_191

omit g in
@[reducible] noncomputable def ec27162_8072_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec27162_8072_1_198

omit g in
@[reducible] noncomputable def ec27162_8072_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_179

omit g in
@[reducible] noncomputable def ec27162_8072_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) ec27162_8072_1_221

omit g in
@[reducible] noncomputable def ec27162_8072_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_183

omit g in
@[reducible] noncomputable def ec27162_8072_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) ec27162_8072_1_226

omit g in
@[reducible] noncomputable def ec27162_8072_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) ec27162_8072_1_231

omit g in
@[reducible] noncomputable def ec27162_8072_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162

omit g in
@[reducible] noncomputable def ec27162_8072_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) ec27162_8072_1_180

omit g in
@[reducible] noncomputable def ec27162_8072_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_8072_1_223

omit g in
@[reducible] noncomputable def ec27162_8072_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) ec27162_8072_1_215

omit g in
@[reducible] noncomputable def ec27162_8072_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) ec27162_8072_1_187

omit g in
@[reducible] noncomputable def ec27162_8072_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_174

omit g in
@[reducible] noncomputable def ec27162_8072_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_294

omit g in
@[reducible] noncomputable def ec27162_8072_1_522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_308

omit g in
@[reducible] noncomputable def ec27162_8072_1_528 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_318

omit g in
@[reducible] noncomputable def ec27162_8072_1_748 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_528

omit g in
@[reducible] noncomputable def ec27162_8072_1_1503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_76 ec27162_8072_1_1179 ec27162_8072_1_688

omit g in
@[reducible] noncomputable def ec27162_8072_1_1509 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec27162_8072_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec27162_8072_1_41 ec27162_8072_1_1179 ec27162_8072_1_656

omit g in
@[reducible] noncomputable def ec27162_8072_1_1511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_8072_1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec27162_8072_1_87 ec27162_8072_1_1179 ec27162_8072_1_669

omit g in
@[reducible] noncomputable def ec27162_8072_1_1512 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_8072_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec27162_8072_1_53 ec27162_8072_1_1179 ec27162_8072_1_747

omit g in
@[reducible] noncomputable def ec27162_8072_1_1513 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_8072_1_223) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) ec27162_8072_1_223 (ec27162_8072_1_706 H B) (ec27162_8072_1_1111 H)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec27162_8072_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec27162_8072_1_119 ec27162_8072_1_1179 ec27162_8072_1_695

omit g in
@[reducible] noncomputable def ec27162_8072_1_1522 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) ec27162_8072_1_215) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) ec27162_8072_1_215 (ec27162_8072_1_706 H B) (ec27162_8072_1_1144 H)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1523 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec27162_8072_1_116) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec27162_8072_1_116 ec27162_8072_1_1179 ec27162_8072_1_625

omit g in
@[reducible] noncomputable def ec27162_8072_1_1581 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) ec27162_8072_1_162 (ec27162_8072_1_108 H) (ec27162_8072_1_1354 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1593 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) ec27162_8072_1_201 (ec27162_8072_1_108 H) (ec27162_8072_1_1350 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1607 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec27162_8072_1_117) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec27162_8072_1_117 (ec27162_8072_1_1349 B) (ec27162_8072_1_259 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1615 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec27162_8072_1_12) :=
  fun (B : Real) ↦ ec27162_8072_1_236 B (ec27162_8072_1_1474 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1616 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_83) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) ec27162_8072_1_83 (ec27162_8072_1_1349 B) (ec27162_8072_1_239 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1630 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec27162_8072_1_12) :=
  fun (B : Real) ↦ ec27162_8072_1_236 (ec27162_8072_1_1343 B) (ec27162_8072_1_264 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1643 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1604584448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) ec27162_8072_1_188) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1604584448) ec27162_8072_1_188 (ec27162_8072_1_706 H B) (ec27162_8072_1_1261 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec27162_8072_1_310) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) ec27162_8072_1_310 ec27162_8072_1_144 ec27162_8072_1_1376

omit g in
@[reducible] noncomputable def ec27162_8072_1_1666 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_289) :=
  ec27162_8072_1_538 ec27162_8072_1_137 ec27162_8072_1_1382

omit g in
@[reducible] noncomputable def ec27162_8072_1_1667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_289) :=
  ec27162_8072_1_538 ec27162_8072_1_141 ec27162_8072_1_1364

omit g in
@[reducible] noncomputable def ec27162_8072_1_1672 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_176 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176) :=
  ec27162_8072_1_295 ec27162_8072_1_1536

omit g in
@[reducible] noncomputable def ec27162_8072_1_1688 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_216) :=
  fun (H c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_216 ec27162_8072_1_416 (ec27162_8072_1_1358 H c)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1690 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_183) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_183 ec27162_8072_1_1179 (ec27162_8072_1_1152 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1725 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33960960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) ec27162_8072_1_93) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33960960) ec27162_8072_1_93 (ec27162_8072_1_1410 B) ec27162_8072_1_663

omit g in
@[reducible] noncomputable def ec27162_8072_1_1728 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_8072_1_197) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec27162_8072_1_197 ec27162_8072_1_147 ec27162_8072_1_1511

omit g in
@[reducible] noncomputable def ec27162_8072_1_1731 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_8072_1_164) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec27162_8072_1_164 ec27162_8072_1_137 ec27162_8072_1_1512

omit g in
@[reducible] noncomputable def ec27162_8072_1_1733 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec27162_8072_1_199) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec27162_8072_1_199 ec27162_8072_1_137 ec27162_8072_1_1523

omit g in
@[reducible] noncomputable def ec27162_8072_1_1735 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec27162_8072_1_194) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec27162_8072_1_194 ec27162_8072_1_147 ec27162_8072_1_1509

omit g in
@[reducible] noncomputable def ec27162_8072_1_1741 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_8072_1_353) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) ec27162_8072_1_353 (ec27162_8072_1_109 B) (ec27162_8072_1_1513 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1748 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_204) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) ec27162_8072_1_204 (ec27162_8072_1_769 H K) (ec27162_8072_1_1344 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1749 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_224) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) ec27162_8072_1_224 (ec27162_8072_1_769 H K) (ec27162_8072_1_1352 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1755 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) ec27162_8072_1_360) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) ec27162_8072_1_360 (ec27162_8072_1_109 B) (ec27162_8072_1_1522 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) ec27162_8072_1_180) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) ec27162_8072_1_180 ec27162_8072_1_1179 ec27162_8072_1_1232

omit g in
@[reducible] noncomputable def ec27162_8072_1_1794 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) ec27162_8072_1_209) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) ec27162_8072_1_209 ec27162_8072_1_1179 ec27162_8072_1_1235

omit g in
@[reducible] noncomputable def ec27162_8072_1_1800 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec27162_8072_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec27162_8072_1_35 ec27162_8072_1_1493 ec27162_8072_1_601

omit g in
@[reducible] noncomputable def ec27162_8072_1_1806 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) ec27162_8072_1_226) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) ec27162_8072_1_226 ec27162_8072_1_1179 ec27162_8072_1_1238

omit g in
@[reducible] noncomputable def ec27162_8072_1_1808 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_191) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_191 ec27162_8072_1_1179 ec27162_8072_1_1231

omit g in
@[reducible] noncomputable def ec27162_8072_1_1809 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) ec27162_8072_1_231) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335240) ec27162_8072_1_231 ec27162_8072_1_1179 ec27162_8072_1_1236

omit g in
@[reducible] noncomputable def ec27162_8072_1_1816 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14148703232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14148703232) ec27162_8072_1_101) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14148703232) ec27162_8072_1_101 (ec27162_8072_1_1526 H B) ec27162_8072_1_700

omit g in
@[reducible] noncomputable def ec27162_8072_1_1832 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3298613220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3298613220) ec27162_8072_1_91) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3298613220) ec27162_8072_1_91 (ec27162_8072_1_1526 H B) ec27162_8072_1_615

omit g in
@[reducible] noncomputable def ec27162_8072_1_1835 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_47) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_47 (ec27162_8072_1_1537 H B) ec27162_8072_1_631

omit g in
@[reducible] noncomputable def ec27162_8072_1_1837 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_16) :=
  ec27162_8072_1_173 ec27162_8072_1_1536 ec27162_8072_1_606

omit g in
@[reducible] noncomputable def ec27162_8072_1_1842 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526336) ec27162_8072_1_113) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526336) ec27162_8072_1_113 (ec27162_8072_1_1535 H B) ec27162_8072_1_699

omit g in
@[reducible] noncomputable def ec27162_8072_1_1843 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000044) ec27162_8072_1_182) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000044) ec27162_8072_1_182 (ec27162_8072_1_1349 B) (ec27162_8072_1_1062 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1847 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_307) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) ec27162_8072_1_307 (ec27162_8072_1_266 K) (ec27162_8072_1_1593 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1852 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_338) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) ec27162_8072_1_338 (ec27162_8072_1_266 K) (ec27162_8072_1_1581 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1875 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7236224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) ec27162_8072_1_122) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7236224) ec27162_8072_1_122 (ec27162_8072_1_1564 H B) ec27162_8072_1_653

omit g in
@[reducible] noncomputable def ec27162_8072_1_1889 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) ec27162_8072_1_27 (ec27162_8072_1_1601 H K) ec27162_8072_1_746

omit g in
@[reducible] noncomputable def ec27162_8072_1_1892 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_70) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) ec27162_8072_1_70 (ec27162_8072_1_1587 H B) ec27162_8072_1_719

omit g in
@[reducible] noncomputable def ec27162_8072_1_1899 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) ec27162_8072_1_9 (ec27162_8072_1_1601 H K) ec27162_8072_1_687

omit g in
@[reducible] noncomputable def ec27162_8072_1_1956 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33960960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) ec27162_8072_1_177) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33960960) ec27162_8072_1_177 ec27162_8072_1_151 (ec27162_8072_1_1725 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1982 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_294) :=
  fun (H c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_294 (ec27162_8072_1_253 c) (ec27162_8072_1_1688 H c)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1989 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_318) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_318 ec27162_8072_1_151 (ec27162_8072_1_1690 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2030 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176) :=
  fun (B : Real) ↦ ec27162_8072_1_590 B ec27162_8072_1_1837

omit g in
@[reducible] noncomputable def ec27162_8072_1_2031 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) ec27162_8072_1_337) :=
  fun (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335240) ec27162_8072_1_337 (ec27162_8072_1_108 H) ec27162_8072_1_1809

omit g in
@[reducible] noncomputable def ec27162_8072_1_2033 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176) :=
  fun (B : Real) ↦ ec27162_8072_1_1672 (ec27162_8072_1_1146 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2043 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176) :=
  ec27162_8072_1_1672 ec27162_8072_1_1166

omit g in
@[reducible] noncomputable def ec27162_8072_1_2047 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176) :=
  ec27162_8072_1_295 ec27162_8072_1_148 ec27162_8072_1_1837

omit g in
@[reducible] noncomputable def ec27162_8072_1_2067 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) ec27162_8072_1_206 ec27162_8072_1_137 (ec27162_8072_1_1889 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2075 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec27162_8072_1_45) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec27162_8072_1_45 (ec27162_8072_1_1786 H B) ec27162_8072_1_759

omit g in
@[reducible] noncomputable def ec27162_8072_1_2076 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235556982788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) ec27162_8072_1_28) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235556982788) ec27162_8072_1_28 (ec27162_8072_1_1786 H B) ec27162_8072_1_657

omit g in
@[reducible] noncomputable def ec27162_8072_1_2077 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) ec27162_8072_1_31) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526344) ec27162_8072_1_31 (ec27162_8072_1_1786 H B) ec27162_8072_1_723

omit g in
@[reducible] noncomputable def ec27162_8072_1_2081 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) ec27162_8072_1_185 ec27162_8072_1_137 (ec27162_8072_1_1899 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2088 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3298613220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3298613220) ec27162_8072_1_165) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3298613220) ec27162_8072_1_165 (ec27162_8072_1_551 H B) (ec27162_8072_1_1832 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2101 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5179720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) ec27162_8072_1_221) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5179720) ec27162_8072_1_221 (ec27162_8072_1_1564 H B) ec27162_8072_1_1234

omit g in
@[reducible] noncomputable def ec27162_8072_1_2111 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33960960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) ec27162_8072_1_306) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33960960) ec27162_8072_1_306 (ec27162_8072_1_109 B) (ec27162_8072_1_1956 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2113 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_528) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_528 B (ec27162_8072_1_1989 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2115 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) ec27162_8072_1_339) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) ec27162_8072_1_339 (ec27162_8072_1_706 H B) ec27162_8072_1_1791

omit g in
@[reducible] noncomputable def ec27162_8072_1_2143 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_470) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_470 (ec27162_8072_1_109 B) (ec27162_8072_1_1982 H c)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2169 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_308) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_308 (ec27162_8072_1_928 H K) ec27162_8072_1_1808

omit g in
@[reducible] noncomputable def ec27162_8072_1_2174 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) ec27162_8072_1_331) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) ec27162_8072_1_331 (ec27162_8072_1_928 H K) ec27162_8072_1_1806

omit g in
@[reducible] noncomputable def ec27162_8072_1_2175 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) ec27162_8072_1_304) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) ec27162_8072_1_304 (ec27162_8072_1_928 H K) ec27162_8072_1_1794

omit g in
@[reducible] noncomputable def ec27162_8072_1_2221 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_179) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_179 ec27162_8072_1_1179 (ec27162_8072_1_1835 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2296 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_174) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_174 (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_1503

omit g in
@[reducible] noncomputable def ec27162_8072_1_2300 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_522) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_522 (ec27162_8072_1_108 H) (ec27162_8072_1_2169 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2304 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_748) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_748 ec27162_8072_1_135 (ec27162_8072_1_2113 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2305 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_298) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) ec27162_8072_1_298 (ec27162_8072_1_943 H K) (ec27162_8072_1_2067 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2307 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_299) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) ec27162_8072_1_299 (ec27162_8072_1_943 H K) (ec27162_8072_1_2081 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2319 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7236224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) ec27162_8072_1_187) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7236224) ec27162_8072_1_187 (ec27162_8072_1_1410 B) (ec27162_8072_1_1875 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2326 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_311) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_311 (ec27162_8072_1_263 B) (ec27162_8072_1_2221 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2337 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14148703232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14148703232) ec27162_8072_1_200) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14148703232) ec27162_8072_1_200 (ec27162_8072_1_1564 H B) (ec27162_8072_1_1816 H B)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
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

@[reducible] noncomputable def ec74239_1547_1_252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_243 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


