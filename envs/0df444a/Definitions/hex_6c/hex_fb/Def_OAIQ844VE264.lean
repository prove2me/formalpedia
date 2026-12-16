-- Prove2me | Definitions.hex_6c.hex_fb.Def_OAIQ844VE264
-- name    : OAIQ844VE264
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:19:10.086457+00:00
-- url     : https://prove2.me/theorems/6cfb5759-674a-5448-834a-ec637e6627cd
-- title:
--   Definitions bundle OAIQ844VE264 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 117 declarations of OpenAI's Lean: 115 definitions and 2 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_31`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_36`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_37`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_47`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_51`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_550`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_616`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_680`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_737`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_796`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1025`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2074`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2076`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2077`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2078`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2079`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2084`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2087`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2090`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2870`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2874`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2876`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2882`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2884`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2918`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2920`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2922`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2924`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2935`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2952`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2953`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2965`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2970`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2980`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2983`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2984`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2987`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2992` and 75 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE238`, `OAIQ844VE249`, `OAIQ844VE250`, `OAIQ844VE251` and `OAIQ844VE252` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE276`, `OAIQ844VE277`, `OAIQ844VE278`, `OAIQ844VE279`, `OAIQ844VE280`, `OAIQ844VE281`, `OAIQ844VE282`, `OAIQ844VE283` and `OAIQ844VE284`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_2e.hex_fa.Def_OAIQ844VE238
import Definitions.hex_ca.hex_73.Def_OAIQ844VE249
import Definitions.hex_b7.hex_d5.Def_OAIQ844VE250
import Definitions.hex_ab.hex_46.Def_OAIQ844VE251
import Definitions.hex_b2.hex_9d.Def_OAIQ844VE252

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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
theorem ec70422_1646_1_1571 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_572 ec70422_1646_1_717) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) ↦ ec70422_1646_1_1371 n K I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec70422_1646_1_81 I ec_h0) n hi (ec70422_1646_1_48 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_12 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_390 (ec70422_1646_1_12 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_43 ec70422_1646_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466 (ec70422_1646_1_304 ec70422_1646_1_736) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_43 (nat_lit 0) ec70422_1646_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_1646_1_597) (ec70422_1646_1_592 (nat_lit 1) ec70422_1646_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec70422_1646_1_1062) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70422_1646_1_611 ec70422_1646_1_302 ec70422_1646_1_736 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1646_1_597 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_46 (nat_lit 0) ec70422_1646_1_203 ec70422_1646_1_606 (ec70422_1646_1_593 ec70422_1646_1_20 ec70422_1646_1_46 ec70422_1646_1_153 ec70422_1646_1_972) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_388 ec70422_1646_1_46 ec70422_1646_1_1293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_1646_1_46 ec70422_1646_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))) (ec70422_1646_1_611 ec70422_1646_1_312 ec70422_1646_1_568 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1646_1_597 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_44 (nat_lit 0) ec70422_1646_1_284 ec70422_1646_1_606 (ec70422_1646_1_593 ec70422_1646_1_59 ec70422_1646_1_44 ec70422_1646_1_343 ec70422_1646_1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543 (Nat.add ec70422_1646_1_258 ec70422_1646_1_383) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_44 (nat_lit 0) (ec70422_1646_1_97 ec70422_1646_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_1646_1_634) (ec70422_1646_1_632 ec70422_1646_1_8 ec70422_1646_1_44 ec70422_1646_1_434 ec70422_1646_1_629) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1646_1_634 ec70422_1646_1_258 ec70422_1646_1_383 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1646_1_634 ec70422_1646_1_185 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1646_1_634 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_388 (nat_lit 0) ec70422_1646_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1646_1_634) (ec70422_1646_1_636 (nat_lit 1) ec70422_1646_1_388 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec70422_1646_1_1013) ec70422_1646_1_1293)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1646_1_634 ec70422_1646_1_413 ec70422_1646_1_94 ec70422_1646_1_175 ec70422_1646_1_243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1646_1_634 ec70422_1646_1_388 ec70422_1646_1_113 (nat_lit 594) (ec70422_1646_1_632 (nat_lit 1) ec70422_1646_1_388 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec70422_1646_1_1013)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1646_1_634 ec70422_1646_1_44 ec70422_1646_1_191 (nat_lit 256) (ec70422_1646_1_636 ec70422_1646_1_8 ec70422_1646_1_44 ec70422_1646_1_434 ec70422_1646_1_629)) ec70422_1646_1_262))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1646_1_597 ec70422_1646_1_228 ec70422_1646_1_43 ec70422_1646_1_442 ec70422_1646_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec70422_1646_1_597 ec70422_1646_1_96 ec70422_1646_1_44 ec70422_1646_1_294 ec70422_1646_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1646_1_597 ec70422_1646_1_46 ec70422_1646_1_219 (nat_lit 1) (ec70422_1646_1_592 ec70422_1646_1_20 ec70422_1646_1_46 ec70422_1646_1_153 ec70422_1646_1_972)) (ec70422_1646_1_592 ec70422_1646_1_59 ec70422_1646_1_44 ec70422_1646_1_343 ec70422_1646_1_594)) (ec70422_1646_1_593 (nat_lit 1) ec70422_1646_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec70422_1646_1_1062) ec70422_1646_1_260)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_1646_1_390 ec70422_1646_1_43 ec70422_1646_1_432)) (ec70422_1646_1_1290 n hn))))

omit [Fintype I] in
theorem ec70422_1646_1_1581 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 104857599)) ec70422_1646_1_915) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) ↦ ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_915 Bool.false (nat_lit 104857599) (ec70422_1646_1_1571 n K I ec_h0 hn hi)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73929_4268_1_6

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_31

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_31

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_47 :
    Nat :=
  ec73929_4268_1_37 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_51 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec73929_4268_1_47

end

/-! ## Single correction -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_550 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_488 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_616 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_550 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_680 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_616 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_737 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_680 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_796 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_737 p ec_h0

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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
@[reducible] noncomputable def ec27162_7006_1_918 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_881

omit g in
@[reducible] noncomputable def ec27162_7006_1_939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_918

omit g in
@[reducible] noncomputable def ec27162_7006_1_958 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_939

omit g in
@[reducible] noncomputable def ec27162_7006_1_995 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_958

omit g in
@[reducible] noncomputable def ec27162_7006_1_1025 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_995

omit g in
@[reducible] noncomputable def ec27162_7006_1_2074 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_884) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_884 (ec27162_7006_1_1125 B K) (ec27162_7006_1_2055 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2076 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_911) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_911 ec27162_7006_1_89 (ec27162_7006_1_2074 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2077 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_918) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_918 (ec27162_7006_1_1125 B K) (ec27162_7006_1_2060 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2078 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_934) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_934 (ec27162_7006_1_56 H) (ec27162_7006_1_2076 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2079 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_939) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_939 ec27162_7006_1_89 (ec27162_7006_1_2077 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2084 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_965) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_965 ec27162_7006_1_85 (ec27162_7006_1_2078 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2087 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_958) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_958 (ec27162_7006_1_56 H) (ec27162_7006_1_2079 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2090 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2102 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_995) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_995 ec27162_7006_1_85 (ec27162_7006_1_2087 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2104 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2870 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_592 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2874 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1249 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2876 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_662 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2882 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_117) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1115 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2884 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_996 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2918 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_117) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2882 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2920 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2874 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2922 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2884 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2924 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2876 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2935 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2876 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2952 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_7006_1_1795 H K

omit g in
@[reducible] noncomputable def ec27162_7006_1_2953 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_362) :=
  fun (H K : Real) ↦ ec27162_7006_1_1687 H K

omit g in
@[reducible] noncomputable def ec27162_7006_1_2965 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (A H : Real) ↦ ec27162_7006_1_595 A H

omit g in
@[reducible] noncomputable def ec27162_7006_1_2970 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) ↦ ec27162_7006_1_1541 H B K

omit g in
@[reducible] noncomputable def ec27162_7006_1_2980 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_662 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2983 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_746 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2984 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1208 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2987 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_755 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_2992 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1556 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3000 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 265320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 265320) ec27162_7006_1_145) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1701 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3012 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1527 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3013 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1852 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3017 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1647 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3021 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1645 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3022 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1550 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3025 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1542 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3033 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1753 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3047 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2984 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3050 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2983 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3054 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2987 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3055 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2980 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3058 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3012 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3066 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3025 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3067 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3033 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3070 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3022 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3071 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3017 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3084 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (A H : Real) ↦ ec27162_7006_1_2965 A H

omit g in
@[reducible] noncomputable def ec27162_7006_1_3086 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_7006_1_2952 H K

omit g in
@[reducible] noncomputable def ec27162_7006_1_3087 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_362) :=
  fun (H K : Real) ↦ ec27162_7006_1_2953 H K

omit g in
@[reducible] noncomputable def ec27162_7006_1_3107 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) ↦ ec27162_7006_1_2970 H B K

omit g in
@[reducible] noncomputable def ec27162_7006_1_3116 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3012 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3118 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3021 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3119 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3025 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3124 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3013 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3136 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 265320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 265320) ec27162_7006_1_145) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3000 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3146 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (A H : Real) ↦ ec27162_7006_1_3084 A H

omit g in
@[reducible] noncomputable def ec27162_7006_1_3152 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3118 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3154 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3116 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3157 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_362) :=
  fun (H K : Real) ↦ ec27162_7006_1_3087 H K

omit g in
@[reducible] noncomputable def ec27162_7006_1_3158 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_7006_1_3086 H K

omit g in
@[reducible] noncomputable def ec27162_7006_1_3182 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) ↦ ec27162_7006_1_3107 H B K

omit g in
@[reducible] noncomputable def ec27162_7006_1_3191 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3124 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3205 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3119 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_7006_1_3206 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 265320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 265320) ec27162_7006_1_145) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_3136 A D κ H c B K S

omit g in
@[reducible] noncomputable def ec27162_8072_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_20 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_172 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec27162_8072_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_99) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec27162_8072_1_99

omit g in
@[reducible] noncomputable def ec27162_8072_1_173 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec27162_8072_1_16

omit g in
@[reducible] noncomputable def ec27162_8072_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_16

omit g in
@[reducible] noncomputable def ec27162_8072_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec27162_8072_1_12

omit g in
@[reducible] noncomputable def ec27162_8072_1_236 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec27162_8072_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec27162_8072_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec27162_8072_1_12

omit g in
@[reducible] noncomputable def ec27162_8072_1_239 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))

omit g in
@[reducible] noncomputable def ec27162_8072_1_259 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit g in
@[reducible] noncomputable def ec27162_8072_1_264 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (B : Real) ↦ ec27162_8072_1_20 B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

omit g in
@[reducible] noncomputable def ec27162_8072_1_286 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.d A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_293 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Int → (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.pack A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_309 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.atom A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_319 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_359 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.seed A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_404 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Option.none.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_406 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_929 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_309 A D κ H c S (ec27162_8072_1_319 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_930 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_319 A D κ H c S (ec27162_8072_1_286 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1022 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Function.comp.{1, 1, 1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S) Int

omit g in
@[reducible] noncomputable def ec27162_8072_1_1452 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Fintype.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (ec27162_8072_1_623 A)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (ec27162_8072_1_623 A) (@Finite.of_fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.finτ A D κ H c S))

omit g in
@[reducible] noncomputable def ec27162_8072_1_1578 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Sum.inr.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)))

omit g in
@[reducible] noncomputable def ec27162_8072_1_1641 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (ec27162_8072_1_1452 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1671 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_86 (ec27162_8072_1_1641 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1695 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Sum.inr.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))))

omit g in
@[reducible] noncomputable def ec27162_8072_1_1696 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1671 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1980 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → (a b : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) → Decidable (@Eq.{1} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (ec27162_8072_1_623 A)) a b) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (a b : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) ↦ @OAI.NumberTheory.Transcendence.PolyAction.Mon.instDecidableEq.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (ec27162_8072_1_623 A) (fun (a b : @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) ↦ Classical.propDecidable (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) a b)) a b

omit g in
@[reducible] noncomputable def ec27162_8072_1_2016 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_763 (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_222

omit g in
@[reducible] noncomputable def ec27162_8072_1_2034 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_342 (ec27162_8072_1_1671 A D κ H c S) (ec27162_8072_1_793 H c)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2036 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_2016 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2059 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_2034 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2091 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_342 (ec27162_8072_1_2016 A D κ H c S)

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

@[reducible] noncomputable def ec74239_1547_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_115

@[reducible] noncomputable def ec74239_1547_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_235

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


