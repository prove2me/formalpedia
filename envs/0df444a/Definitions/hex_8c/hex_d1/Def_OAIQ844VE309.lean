-- Prove2me | Definitions.hex_8c.hex_d1.Def_OAIQ844VE309
-- name    : OAIQ844VE309
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:27.593551+00:00
-- url     : https://prove2.me/theorems/8cd1b242-b40e-5501-9390-40d20fff39f8
-- title:
--   Definitions bundle OAIQ844VE309 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 660 declarations of OpenAI's Lean: 332 definitions and 328 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1006`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1007`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1021`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1023`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1028`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1035`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1038`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1055`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1061`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1064`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1069`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1075`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1085`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1088`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1097`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1099`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1244`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1248`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1255`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1256`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1257`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1258`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1266` and 292 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE293`, `OAIQ844VE295` and `OAIQ844VE297` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE320`, `OAIQ844VE325` and `OAIQ844VE328`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_43.hex_0f.Def_OAIQ844VE293
import Definitions.hex_1d.hex_04.Def_OAIQ844VE295
import Definitions.hex_66.hex_df.Def_OAIQ844VE297

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

variable {ι : Type}

theorem ec73979_3284_1_1456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1350 g p

theorem ec73979_3284_1_1457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1374 g p

theorem ec73979_3284_1_1465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1365 g p

theorem ec73979_3284_1_1468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1333 g p

theorem ec73979_3284_1_1473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1337 g p

theorem ec73979_3284_1_1479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1332 g p

theorem ec73979_3284_1_1485 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1341 g T

theorem ec73979_3284_1_1489 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1357 g p

theorem ec73979_3284_1_1495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1377 g p

theorem ec73979_3284_1_1496 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1366 g p

theorem ec73979_3284_1_1500 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) (ec73979_3284_1_510 g p) ec73979_3284_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1346 g p

theorem ec73979_3284_1_1506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1334 g p

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec24948_4418_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_81

@[reducible] noncomputable def ec24948_4418_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_105

@[reducible] noncomputable def ec24948_4418_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_105

@[reducible] noncomputable def ec24948_4418_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_81

@[reducible] noncomputable def ec24948_4418_1_134 :
    Nat :=
  ec24948_4418_1_126 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_154 :
    Nat :=
  ec24948_4418_1_120 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_156 :
    Nat :=
  ec24948_4418_1_119 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_136

theorem ec24948_4418_1_163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_60 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_60 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec24948_4418_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_137

@[reducible] noncomputable def ec24948_4418_1_167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_143

@[reducible] noncomputable def ec24948_4418_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_137

@[reducible] noncomputable def ec24948_4418_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_130

@[reducible] noncomputable def ec24948_4418_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_132

@[reducible] noncomputable def ec24948_4418_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_130

@[reducible] noncomputable def ec24948_4418_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_148

@[reducible] noncomputable def ec24948_4418_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_136

@[reducible] noncomputable def ec24948_4418_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_148

@[reducible] noncomputable def ec24948_4418_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_143

@[reducible] noncomputable def ec24948_4418_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_132

theorem ec24948_4418_1_194 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_4418_1_136) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_136 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec24948_4418_1_136

@[reducible] noncomputable def ec24948_4418_1_195 :
    Nat :=
  ec24948_4418_1_187 (nat_lit 1)

theorem ec24948_4418_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_4418_1_136) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_136 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec24948_4418_1_136

@[reducible] noncomputable def ec24948_4418_1_197 :
    Nat :=
  ec24948_4418_1_119 ec24948_4418_1_56

theorem ec24948_4418_1_201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_4418_1_143) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec24948_4418_1_143

theorem ec24948_4418_1_202 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_4418_1_143) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_143 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec24948_4418_1_143

@[reducible] noncomputable def ec24948_4418_1_203 :
    Nat :=
  ec24948_4418_1_176 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_205 :
    Nat :=
  ec24948_4418_1_181 (nat_lit 1)

theorem ec24948_4418_1_206 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_4418_1_136), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 s ec24948_4418_1_136 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec24948_4418_1_136

@[reducible] noncomputable def ec24948_4418_1_207 :
    Nat :=
  ec24948_4418_1_167 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_208 :
    Nat :=
  ec24948_4418_1_172 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_209 :
    Nat :=
  ec24948_4418_1_182 (nat_lit 1)

theorem ec24948_4418_1_210 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_4418_1_143), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 s ec24948_4418_1_143 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec24948_4418_1_143

@[reducible] noncomputable def ec24948_4418_1_211 :
    Nat :=
  ec24948_4418_1_183 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_212 :
    Nat :=
  ec24948_4418_1_179 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_213 :
    Nat :=
  ec24948_4418_1_166 (nat_lit 1)

theorem ec24948_4418_1_217 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_4418_1_143) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_143 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec24948_4418_1_143

theorem ec24948_4418_1_218 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_4418_1_136) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec24948_4418_1_136

theorem ec24948_4418_1_225 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_4418_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 673028) ec24948_4418_1_130

@[reducible] noncomputable def ec24948_4418_1_226 :
    Nat :=
  ec24948_4418_1_162 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_229 :
    Nat :=
  ec24948_4418_1_126 ec24948_4418_1_50

@[reducible] noncomputable def ec24948_4418_1_230 :
    Nat :=
  ec24948_4418_1_191 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_231 :
    Nat :=
  Nat.mul (nat_lit 70) ec24948_4418_1_156

theorem ec24948_4418_1_232 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_4418_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 673028) ec24948_4418_1_130

theorem ec24948_4418_1_234 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_4418_1_130), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 s ec24948_4418_1_130 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 673028) ec24948_4418_1_130

@[reducible] noncomputable def ec24948_4418_1_235 :
    Nat :=
  ec24948_4418_1_112 ec24948_4418_1_50

theorem ec24948_4418_1_238 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_4418_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 673028) ec24948_4418_1_130

@[reducible] noncomputable def ec24948_4418_1_239 :
    Nat :=
  ec24948_4418_1_177 (nat_lit 1)

theorem ec24948_4418_1_245 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_4418_1_130) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 673028) ec24948_4418_1_130 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 673028) ec24948_4418_1_130

theorem ec24948_4418_1_246 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_4418_1_143) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec24948_4418_1_143 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec24948_4418_1_143

theorem ec24948_4418_1_247 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_4418_1_136) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1076) ec24948_4418_1_136 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec24948_4418_1_136

@[reducible] noncomputable def ec24948_4418_1_248 :
    Nat :=
  ec24948_4418_1_120 ec24948_4418_1_56

@[reducible] noncomputable def ec24948_4418_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_233

@[reducible] noncomputable def ec24948_4418_1_251 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_204

@[reducible] noncomputable def ec24948_4418_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_240

@[reducible] noncomputable def ec24948_4418_1_253 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_237

@[reducible] noncomputable def ec24948_4418_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_240

@[reducible] noncomputable def ec24948_4418_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_242

@[reducible] noncomputable def ec24948_4418_1_256 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_237

@[reducible] noncomputable def ec24948_4418_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_242

@[reducible] noncomputable def ec24948_4418_1_258 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_233

@[reducible] noncomputable def ec24948_4418_1_259 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_204

@[reducible] noncomputable def ec24948_4418_1_261 :
    Nat :=
  ec24948_4418_1_257 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_262 :
    Nat :=
  ec24948_4418_1_255 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_264 :
    Nat :=
  ec24948_4418_1_179 ec24948_4418_1_43

@[reducible] noncomputable def ec24948_4418_1_266 :
    Nat :=
  ec24948_4418_1_250 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_267 :
    Nat :=
  ec24948_4418_1_176 ec24948_4418_1_43

@[reducible] noncomputable def ec24948_4418_1_269 :
    Nat :=
  Nat.mul (nat_lit 5865) ec24948_4418_1_195

@[reducible] noncomputable def ec24948_4418_1_271 :
    Nat :=
  ec24948_4418_1_191 ec24948_4418_1_48

@[reducible] noncomputable def ec24948_4418_1_273 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_229

@[reducible] noncomputable def ec24948_4418_1_274 :
    Nat :=
  ec24948_4418_1_177 ec24948_4418_1_48

@[reducible] noncomputable def ec24948_4418_1_276 :
    Nat :=
  Nat.mul (nat_lit 4) ec24948_4418_1_235

@[reducible] noncomputable def ec24948_4418_1_277 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_4418_1_226

@[reducible] noncomputable def ec24948_4418_1_278 :
    Nat :=
  ec24948_4418_1_182 ec24948_4418_1_40

@[reducible] noncomputable def ec24948_4418_1_279 :
    Nat :=
  ec24948_4418_1_187 ec24948_4418_1_12

@[reducible] noncomputable def ec24948_4418_1_281 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_4418_1_209

@[reducible] noncomputable def ec24948_4418_1_282 :
    Nat :=
  Nat.mul (nat_lit 5865) ec24948_4418_1_207

@[reducible] noncomputable def ec24948_4418_1_283 :
    Nat :=
  ec24948_4418_1_183 ec24948_4418_1_49

@[reducible] noncomputable def ec24948_4418_1_287 :
    Nat :=
  ec24948_4418_1_256 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_289 :
    Nat :=
  ec24948_4418_1_162 ec24948_4418_1_40

@[reducible] noncomputable def ec24948_4418_1_290 :
    Nat :=
  ec24948_4418_1_254 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_291 :
    Nat :=
  ec24948_4418_1_166 ec24948_4418_1_26

@[reducible] noncomputable def ec24948_4418_1_292 :
    Nat :=
  ec24948_4418_1_258 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_296 :
    Nat :=
  Nat.mul (nat_lit 155457) ec24948_4418_1_203

@[reducible] noncomputable def ec24948_4418_1_298 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_4418_1_230

@[reducible] noncomputable def ec24948_4418_1_299 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_4418_1_208

@[reducible] noncomputable def ec24948_4418_1_302 :
    Nat :=
  Nat.mul (nat_lit 155457) ec24948_4418_1_212

@[reducible] noncomputable def ec24948_4418_1_304 :
    Nat :=
  ec24948_4418_1_251 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_308 :
    Nat :=
  Nat.mul (nat_lit 20493) ec24948_4418_1_205

@[reducible] noncomputable def ec24948_4418_1_309 :
    Nat :=
  ec24948_4418_1_172 ec24948_4418_1_26

@[reducible] noncomputable def ec24948_4418_1_312 :
    Nat :=
  ec24948_4418_1_252 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_313 :
    Nat :=
  ec24948_4418_1_253 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_315 :
    Nat :=
  ec24948_4418_1_167 ec24948_4418_1_12

@[reducible] noncomputable def ec24948_4418_1_316 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_4418_1_248

@[reducible] noncomputable def ec24948_4418_1_318 :
    Nat :=
  ec24948_4418_1_181 ec24948_4418_1_49

@[reducible] noncomputable def ec24948_4418_1_319 :
    Nat :=
  ec24948_4418_1_259 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_322 :
    Nat → Nat :=
  Nat.add ec24948_4418_1_269

@[reducible] noncomputable def ec24948_4418_1_330 :
    Nat :=
  ec24948_4418_1_257 ec24948_4418_1_35

@[reducible] noncomputable def ec24948_4418_1_331 :
    Nat :=
  ec24948_4418_1_250 ec24948_4418_1_13

@[reducible] noncomputable def ec24948_4418_1_333 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_4418_1_278

@[reducible] noncomputable def ec24948_4418_1_334 :
    Nat :=
  Nat.mul (nat_lit 594) ec24948_4418_1_309

@[reducible] noncomputable def ec24948_4418_1_335 :
    Nat :=
  ec24948_4418_1_253 ec24948_4418_1_36

@[reducible] noncomputable def ec24948_4418_1_336 :
    Nat :=
  ec24948_4418_1_181 ec24948_4418_1_98

@[reducible] noncomputable def ec24948_4418_1_338 :
    Nat :=
  ec24948_4418_1_162 ec24948_4418_1_99

@[reducible] noncomputable def ec24948_4418_1_340 :
    Nat :=
  ec24948_4418_1_177 ec24948_4418_1_94

@[reducible] noncomputable def ec24948_4418_1_341 :
    Nat :=
  ec24948_4418_1_172 ec24948_4418_1_104

@[reducible] noncomputable def ec24948_4418_1_342 :
    Nat :=
  Nat.mul (nat_lit 5865) ec24948_4418_1_262

@[reducible] noncomputable def ec24948_4418_1_343 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_4418_1_262

@[reducible] noncomputable def ec24948_4418_1_345 :
    Nat :=
  ec24948_4418_1_166 ec24948_4418_1_104

@[reducible] noncomputable def ec24948_4418_1_346 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_4418_1_313

@[reducible] noncomputable def ec24948_4418_1_347 :
    Nat :=
  ec24948_4418_1_183 ec24948_4418_1_98

@[reducible] noncomputable def ec24948_4418_1_348 :
    Nat :=
  ec24948_4418_1_191 ec24948_4418_1_94

@[reducible] noncomputable def ec24948_4418_1_350 :
    Nat :=
  ec24948_4418_1_251 ec24948_4418_1_3

@[reducible] noncomputable def ec24948_4418_1_351 :
    Nat :=
  ec24948_4418_1_254 ec24948_4418_1_42

@[reducible] noncomputable def ec24948_4418_1_352 :
    Nat :=
  ec24948_4418_1_167 ec24948_4418_1_93

@[reducible] noncomputable def ec24948_4418_1_356 :
    Nat :=
  ec24948_4418_1_255 ec24948_4418_1_35

@[reducible] noncomputable def ec24948_4418_1_357 :
    Nat :=
  ec24948_4418_1_182 ec24948_4418_1_99

@[reducible] noncomputable def ec24948_4418_1_358 :
    Nat :=
  ec24948_4418_1_179 ec24948_4418_1_78

@[reducible] noncomputable def ec24948_4418_1_359 :
    Nat :=
  ec24948_4418_1_176 ec24948_4418_1_78

@[reducible] noncomputable def ec24948_4418_1_360 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_4418_1_291

@[reducible] noncomputable def ec24948_4418_1_362 :
    Nat :=
  ec24948_4418_1_187 ec24948_4418_1_93

@[reducible] noncomputable def ec24948_4418_1_363 :
    Nat :=
  ec24948_4418_1_256 ec24948_4418_1_36

@[reducible] noncomputable def ec24948_4418_1_364 :
    Nat :=
  ec24948_4418_1_258 ec24948_4418_1_13

@[reducible] noncomputable def ec24948_4418_1_365 :
    Nat :=
  Nat.mul (nat_lit 20493) ec24948_4418_1_313

@[reducible] noncomputable def ec24948_4418_1_366 :
    Nat :=
  ec24948_4418_1_259 ec24948_4418_1_3

@[reducible] noncomputable def ec24948_4418_1_367 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_4418_1_312

@[reducible] noncomputable def ec24948_4418_1_368 :
    Nat :=
  Nat.mul (nat_lit 6400) ec24948_4418_1_267

@[reducible] noncomputable def ec24948_4418_1_369 :
    Nat :=
  ec24948_4418_1_252 ec24948_4418_1_42

@[reducible] noncomputable def ec24948_4418_1_371 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_4418_1_315

@[reducible] noncomputable def ec24948_4418_1_372 :
    Nat :=
  Nat.mul (nat_lit 6400) ec24948_4418_1_266

@[reducible] noncomputable def ec24948_4418_1_376 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec24948_4418_1_273

@[reducible] noncomputable def ec24948_4418_1_377 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_4418_1_336

@[reducible] noncomputable def ec24948_4418_1_378 :
    Nat :=
  ec24948_4418_1_259 ec24948_4418_1_92

@[reducible] noncomputable def ec24948_4418_1_379 :
    Nat :=
  ec24948_4418_1_256 ec24948_4418_1_84

@[reducible] noncomputable def ec24948_4418_1_380 :
    Nat :=
  ec24948_4418_1_251 ec24948_4418_1_92

@[reducible] noncomputable def ec24948_4418_1_381 :
    Nat :=
  Nat.mul (nat_lit 159873) ec24948_4418_1_366

@[reducible] noncomputable def ec24948_4418_1_382 :
    Nat :=
  Nat.mul (nat_lit 159873) ec24948_4418_1_331

@[reducible] noncomputable def ec24948_4418_1_383 :
    Nat :=
  Nat.mul (nat_lit 6400) ec24948_4418_1_358

@[reducible] noncomputable def ec24948_4418_1_386 :
    Nat :=
  ec24948_4418_1_252 ec24948_4418_1_88

@[reducible] noncomputable def ec24948_4418_1_390 :
    Nat :=
  ec24948_4418_1_257 ec24948_4418_1_85

@[reducible] noncomputable def ec24948_4418_1_391 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_4418_1_345

@[reducible] noncomputable def ec24948_4418_1_392 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_4418_1_352

@[reducible] noncomputable def ec24948_4418_1_393 :
    Nat :=
  ec24948_4418_1_253 ec24948_4418_1_84

@[reducible] noncomputable def ec24948_4418_1_395 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_4418_1_340

@[reducible] noncomputable def ec24948_4418_1_396 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_364

@[reducible] noncomputable def ec24948_4418_1_398 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_4418_1_350

@[reducible] noncomputable def ec24948_4418_1_399 :
    Nat :=
  Nat.mul (nat_lit 12800) ec24948_4418_1_347

@[reducible] noncomputable def ec24948_4418_1_400 :
    Nat :=
  Nat.mul (nat_lit 7) ec24948_4418_1_364

@[reducible] noncomputable def ec24948_4418_1_403 :
    Nat :=
  Nat.mul (nat_lit 155457) ec24948_4418_1_350

@[reducible] noncomputable def ec24948_4418_1_404 :
    Nat :=
  ec24948_4418_1_258 ec24948_4418_1_95

@[reducible] noncomputable def ec24948_4418_1_405 :
    Nat :=
  ec24948_4418_1_254 ec24948_4418_1_88

@[reducible] noncomputable def ec24948_4418_1_406 :
    Nat :=
  ec24948_4418_1_255 ec24948_4418_1_85

@[reducible] noncomputable def ec24948_4418_1_407 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_4418_1_348

theorem ec24948_4418_1_410 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec24948_4418_1_168 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_4418_1_168 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

@[reducible] noncomputable def ec24948_4418_1_411 :
    Nat :=
  ec24948_4418_1_252 ec24948_4418_1_150

@[reducible] noncomputable def ec24948_4418_1_412 :
    Nat :=
  ec24948_4418_1_253 ec24948_4418_1_155

@[reducible] noncomputable def ec24948_4418_1_414 :
    Nat :=
  Nat.mul (nat_lit 1280) ec24948_4418_1_379

@[reducible] noncomputable def ec24948_4418_1_415 :
    Nat :=
  ec24948_4418_1_259 ec24948_4418_1_133

@[reducible] noncomputable def ec24948_4418_1_416 :
    Nat :=
  Nat.mul (nat_lit 6400) ec24948_4418_1_380

@[reducible] noncomputable def ec24948_4418_1_417 :
    Nat :=
  ec24948_4418_1_255 ec24948_4418_1_141

@[reducible] noncomputable def ec24948_4418_1_418 :
    Nat :=
  ec24948_4418_1_254 ec24948_4418_1_150

@[reducible] noncomputable def ec24948_4418_1_419 :
    Nat :=
  ec24948_4418_1_258 ec24948_4418_1_135

@[reducible] noncomputable def ec24948_4418_1_420 :
    Nat :=
  ec24948_4418_1_251 ec24948_4418_1_133

@[reducible] noncomputable def ec24948_4418_1_421 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_404

@[reducible] noncomputable def ec24948_4418_1_424 :
    Nat :=
  ec24948_4418_1_250 ec24948_4418_1_135

@[reducible] noncomputable def ec24948_4418_1_426 :
    Nat :=
  ec24948_4418_1_256 ec24948_4418_1_155

@[reducible] noncomputable def ec24948_4418_1_427 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_4418_1_390

@[reducible] noncomputable def ec24948_4418_1_428 :
    Nat :=
  ec24948_4418_1_257 ec24948_4418_1_141

@[reducible] noncomputable def ec24948_4418_1_434 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 30729)) ec24948_4418_1_396

@[reducible] noncomputable def ec24948_4418_1_441 :
    Nat :=
  Nat.mul (nat_lit 50) ec24948_4418_1_428

@[reducible] noncomputable def ec24948_4418_1_444 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_4418_1_412

@[reducible] noncomputable def ec24948_4418_1_447 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_4418_1_424

@[reducible] noncomputable def ec24948_4418_1_448 :
    Nat :=
  Nat.add ec24948_4418_1_276 ec24948_4418_1_134

theorem ec24948_4418_1_450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec24948_4418_1_423 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_423 g)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_423 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec24948_4418_1_423 g))) (And (@LT.lt.{0} Real Real.instLT (ec24948_4418_1_423 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec24948_4418_1_423 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_423 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec24948_4418_1_423 g))) (@LE.le.{0} Real Real.instLE (ec24948_4418_1_423 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec24948_4418_1_423 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec24948_4418_1_423 g)

@[reducible] noncomputable def ec24948_4418_1_451 :
    Nat :=
  Nat.mul (nat_lit 35) ec24948_4418_1_419

@[reducible] noncomputable def ec24948_4418_1_453 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_4418_1_420

@[reducible] noncomputable def ec24948_4418_1_454 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_4418_1_426

@[reducible] noncomputable def ec24948_4418_1_461 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63999)) ec24948_4418_1_421

@[reducible] noncomputable def ec24948_4418_1_494 :
    Nat :=
  Nat.add ec24948_4418_1_289 ec24948_4418_1_357

@[reducible] noncomputable def ec24948_4418_1_495 :
    Nat :=
  Nat.add ec24948_4418_1_362 ec24948_4418_1_315

@[reducible] noncomputable def ec24948_4418_1_496 :
    Nat :=
  Nat.add ec24948_4418_1_267 ec24948_4418_1_359

@[reducible] noncomputable def ec24948_4418_1_497 :
    Nat :=
  Nat.add ec24948_4418_1_338 ec24948_4418_1_289

@[reducible] noncomputable def ec24948_4418_1_498 :
    Nat :=
  Nat.add ec24948_4418_1_299 ec24948_4418_1_360

@[reducible] noncomputable def ec24948_4418_1_503 :
    Nat :=
  Nat.add ec24948_4418_1_279 ec24948_4418_1_352

@[reducible] noncomputable def ec24948_4418_1_506 :
    Nat :=
  ec24948_4418_1_322 ec24948_4418_1_371

@[reducible] noncomputable def ec24948_4418_1_507 :
    Nat :=
  Nat.add ec24948_4418_1_359 ec24948_4418_1_264

@[reducible] noncomputable def ec24948_4418_1_509 :
    Nat :=
  Nat.add ec24948_4418_1_277 ec24948_4418_1_333

@[reducible] noncomputable def ec24948_4418_1_511 :
    Nat :=
  Nat.add ec24948_4418_1_290 ec24948_4418_1_351

@[reducible] noncomputable def ec24948_4418_1_512 :
    Nat :=
  Nat.add ec24948_4418_1_368 ec24948_4418_1_296

@[reducible] noncomputable def ec24948_4418_1_514 :
    Nat → Nat :=
  Nat.add ec24948_4418_1_509

@[reducible] noncomputable def ec24948_4418_1_515 :
    Nat :=
  Nat.add ec24948_4418_1_377 ec24948_4418_1_283

@[reducible] noncomputable def ec24948_4418_1_519 :
    Nat :=
  Nat.add ec24948_4418_1_296 ec24948_4418_1_383

@[reducible] noncomputable def ec24948_4418_1_520 :
    Nat :=
  Nat.add ec24948_4418_1_407 ec24948_4418_1_274

@[reducible] noncomputable def ec24948_4418_1_521 :
    Nat :=
  ec24948_4418_1_322 ec24948_4418_1_392

@[reducible] noncomputable def ec24948_4418_1_522 :
    Nat :=
  Nat.add ec24948_4418_1_308 ec24948_4418_1_399

@[reducible] noncomputable def ec24948_4418_1_523 :
    Nat :=
  Nat.add ec24948_4418_1_298 ec24948_4418_1_395

@[reducible] noncomputable def ec24948_4418_1_526 :
    Nat :=
  ec24948_4418_1_6 ec24948_4418_1_494

@[reducible] noncomputable def ec24948_4418_1_528 :
    Nat :=
  ec24948_4418_1_6 ec24948_4418_1_497

@[reducible] noncomputable def ec24948_4418_1_529 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec24948_4418_1_498

@[reducible] noncomputable def ec24948_4418_1_530 :
    Nat :=
  ec24948_4418_1_55 ec24948_4418_1_507

@[reducible] noncomputable def ec24948_4418_1_531 :
    Nat :=
  ec24948_4418_1_28 ec24948_4418_1_503

@[reducible] noncomputable def ec24948_4418_1_532 :
    Nat :=
  ec24948_4418_1_55 ec24948_4418_1_496

@[reducible] noncomputable def ec24948_4418_1_533 :
    Nat :=
  ec24948_4418_1_28 ec24948_4418_1_495

@[reducible] noncomputable def ec24948_4418_1_538 :
    Nat :=
  Nat.add ec24948_4418_1_372 ec24948_4418_1_382

@[reducible] noncomputable def ec24948_4418_1_541 :
    Nat :=
  Nat.add ec24948_4418_1_334 ec24948_4418_1_391

@[reducible] noncomputable def ec24948_4418_1_542 :
    Nat :=
  Nat.add ec24948_4418_1_367 ec24948_4418_1_405

@[reducible] noncomputable def ec24948_4418_1_543 :
    Nat :=
  ec24948_4418_1_37 ec24948_4418_1_515

@[reducible] noncomputable def ec24948_4418_1_544 :
    Nat :=
  ec24948_4418_1_18 ec24948_4418_1_522

@[reducible] noncomputable def ec24948_4418_1_548 :
    Nat :=
  ec24948_4418_1_39 ec24948_4418_1_523

@[reducible] noncomputable def ec24948_4418_1_549 :
    Nat :=
  ec24948_4418_1_6 ec24948_4418_1_520

@[reducible] noncomputable def ec24948_4418_1_554 :
    Nat :=
  Nat.add ec24948_4418_1_342 ec24948_4418_1_427

@[reducible] noncomputable def ec24948_4418_1_558 :
    Nat :=
  Nat.add ec24948_4418_1_365 ec24948_4418_1_414

@[reducible] noncomputable def ec24948_4418_1_565 :
    Nat :=
  ec24948_4418_1_6 ec24948_4418_1_541

@[reducible] noncomputable def ec24948_4418_1_566 :
    Nat :=
  ec24948_4418_1_18 ec24948_4418_1_538

@[reducible] noncomputable def ec24948_4418_1_577 :
    Nat :=
  Nat.add ec24948_4418_1_343 ec24948_4418_1_441

@[reducible] noncomputable def ec24948_4418_1_579 :
    Nat :=
  Nat.add ec24948_4418_1_378 ec24948_4418_1_415

@[reducible] noncomputable def ec24948_4418_1_583 :
    Nat :=
  Nat.add ec24948_4418_1_346 ec24948_4418_1_454

@[reducible] noncomputable def ec24948_4418_1_589 :
    Nat :=
  Nat.add ec24948_4418_1_406 ec24948_4418_1_417

@[reducible] noncomputable def ec24948_4418_1_590 :
    Nat :=
  Nat.add ec24948_4418_1_386 ec24948_4418_1_418

@[reducible] noncomputable def ec24948_4418_1_591 :
    Nat :=
  Nat.add ec24948_4418_1_416 ec24948_4418_1_403

@[reducible] noncomputable def ec24948_4418_1_593 :
    Nat :=
  ec24948_4418_1_6 ec24948_4418_1_558

@[reducible] noncomputable def ec24948_4418_1_595 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec24948_4418_1_554

@[reducible] noncomputable def ec24948_4418_1_597 :
    Nat :=
  Nat.add ec24948_4418_1_444 ec24948_4418_1_393

@[reducible] noncomputable def ec24948_4418_1_603 :
    Nat :=
  Nat.add ec24948_4418_1_453 ec24948_4418_1_398

@[reducible] noncomputable def ec24948_4418_1_604 :
    Nat :=
  Nat.add ec24948_4418_1_447 ec24948_4418_1_400

theorem ec24948_4418_1_612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_81 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g)

@[reducible] noncomputable def ec24948_4418_1_613 :
    Nat :=
  ec24948_4418_1_37 ec24948_4418_1_583

theorem ec24948_4418_1_614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_81 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g)

@[reducible] noncomputable def ec24948_4418_1_615 :
    Nat :=
  ec24948_4418_1_6 ec24948_4418_1_591

theorem ec24948_4418_1_617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g) ec24948_4418_1_81 (ec24948_4418_1_536 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g)

@[reducible] noncomputable def ec24948_4418_1_618 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605

@[reducible] noncomputable def ec24948_4418_1_619 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605

@[reducible] noncomputable def ec24948_4418_1_620 :
    Nat :=
  ec24948_4418_1_28 ec24948_4418_1_577

@[reducible] noncomputable def ec24948_4418_1_623 :
    Nat :=
  ec24948_4418_1_618 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_630 :
    Nat :=
  ec24948_4418_1_619 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_635 :
    Nat :=
  ec24948_4418_1_55 ec24948_4418_1_603

@[reducible] noncomputable def ec24948_4418_1_636 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 223999)) ec24948_4418_1_604

@[reducible] noncomputable def ec24948_4418_1_639 :
    Nat :=
  Nat.add ec24948_4418_1_461 ec24948_4418_1_434

@[reducible] noncomputable def ec24948_4418_1_640 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_4418_1_630

@[reducible] noncomputable def ec24948_4418_1_643 :
    Nat :=
  Nat.mul (nat_lit 70) ec24948_4418_1_623

@[reducible] noncomputable def ec24948_4418_1_647 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_23

@[reducible] noncomputable def ec24948_4418_1_649 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_623

@[reducible] noncomputable def ec24948_4418_1_650 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_23

@[reducible] noncomputable def ec24948_4418_1_651 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec24948_4418_1_623

theorem ec24948_4418_1_652 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555 ec24948_4418_1_148 ec24948_4418_1_555 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555

theorem ec24948_4418_1_654 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562

theorem ec24948_4418_1_655 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562

theorem ec24948_4418_1_656 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_564 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_564) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_136 d) :=
  ec24948_4418_1_196 ec24948_4418_1_564

theorem ec24948_4418_1_658 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562 ec24948_4418_1_132 ec24948_4418_1_562 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562

theorem ec24948_4418_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555

theorem ec24948_4418_1_661 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555

theorem ec24948_4418_1_664 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555

theorem ec24948_4418_1_665 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_564 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_564 d t :=
  ec24948_4418_1_218 ec24948_4418_1_564

theorem ec24948_4418_1_667 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_564 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_564) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_136 d) :=
  ec24948_4418_1_194 ec24948_4418_1_564

theorem ec24948_4418_1_668 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562

theorem ec24948_4418_1_669 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_564 ec24948_4418_1_136 ec24948_4418_1_564 :=
  ec24948_4418_1_206 ec24948_4418_1_564

theorem ec24948_4418_1_670 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_657 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_4418_1_657

theorem ec24948_4418_1_676 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_653 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_4418_1_653

theorem ec24948_4418_1_677 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_4418_1_653

theorem ec24948_4418_1_678 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_653 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_653 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_4418_1_653

theorem ec24948_4418_1_679 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_666 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_4418_1_666

theorem ec24948_4418_1_680 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_657 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_657 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_4418_1_657

theorem ec24948_4418_1_681 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_4418_1_657

@[reducible] noncomputable def ec24948_4418_1_683 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_108

@[reducible] noncomputable def ec24948_4418_1_684 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_108

@[reducible] noncomputable def ec24948_4418_1_689 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1633484799749972638719)) ec24948_4418_1_649

@[reducible] noncomputable def ec24948_4418_1_691 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_4418_1_684

@[reducible] noncomputable def ec24948_4418_1_693 :
    Nat :=
  Nat.add ec24948_4418_1_411 ec24948_4418_1_511

@[reducible] noncomputable def ec24948_4418_1_694 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_149

@[reducible] noncomputable def ec24948_4418_1_701 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_149

@[reducible] noncomputable def ec24948_4418_1_702 :
    Nat :=
  Nat.mul (nat_lit 1) ec24948_4418_1_683

theorem ec24948_4418_1_703 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626

theorem ec24948_4418_1_704 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626 ec24948_4418_1_105 ec24948_4418_1_626 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626

theorem ec24948_4418_1_707 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626

theorem ec24948_4418_1_710 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_705 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_4418_1_705

@[reducible] noncomputable def ec24948_4418_1_713 :
    Nat :=
  Nat.add ec24948_4418_1_304 ec24948_4418_1_579

@[reducible] noncomputable def ec24948_4418_1_714 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_228

theorem ec24948_4418_1_716 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_4418_1_705

@[reducible] noncomputable def ec24948_4418_1_720 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_228

@[reducible] noncomputable def ec24948_4418_1_724 :
    Nat :=
  ec24948_4418_1_39 ec24948_4418_1_693

@[reducible] noncomputable def ec24948_4418_1_742 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_284

@[reducible] noncomputable def ec24948_4418_1_743 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_284

@[reducible] noncomputable def ec24948_4418_1_744 :
    Nat :=
  Nat.add ec24948_4418_1_589 ec24948_4418_1_330

@[reducible] noncomputable def ec24948_4418_1_745 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec24948_4418_1_713

@[reducible] noncomputable def ec24948_4418_1_753 :
    Nat :=
  Nat.add ec24948_4418_1_597 ec24948_4418_1_363

@[reducible] noncomputable def ec24948_4418_1_755 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_349

@[reducible] noncomputable def ec24948_4418_1_758 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_349

@[reducible] noncomputable def ec24948_4418_1_763 :
    Nat :=
  ec24948_4418_1_37 ec24948_4418_1_744

@[reducible] noncomputable def ec24948_4418_1_769 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_385

@[reducible] noncomputable def ec24948_4418_1_771 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_385

@[reducible] noncomputable def ec24948_4418_1_774 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec24948_4418_1_753

@[reducible] noncomputable def ec24948_4418_1_777 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_429

@[reducible] noncomputable def ec24948_4418_1_778 :
    Nat :=
  Nat.mul (nat_lit 100000) ec24948_4418_1_771

@[reducible] noncomputable def ec24948_4418_1_784 :
    Nat :=
  Nat.mul (nat_lit 300) ec24948_4418_1_769

@[reducible] noncomputable def ec24948_4418_1_785 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_429

theorem ec24948_4418_1_789 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_237 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706

theorem ec24948_4418_1_790 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_237 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706

theorem ec24948_4418_1_791 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706

@[reducible] noncomputable def ec24948_4418_1_794 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_445

theorem ec24948_4418_1_796 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706 ec24948_4418_1_237 ec24948_4418_1_706 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706

@[reducible] noncomputable def ec24948_4418_1_799 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_445

theorem ec24948_4418_1_802 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_797 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_797 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_4418_1_797

theorem ec24948_4418_1_805 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_797 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_797 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_4418_1_797

theorem ec24948_4418_1_807 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_797 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_4418_1_797

theorem ec24948_4418_1_809 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_797 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_797 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_797 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_4418_1_797

theorem ec24948_4418_1_810 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_4418_1_797

@[reducible] noncomputable def ec24948_4418_1_813 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_469

theorem ec24948_4418_1_815 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_137 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748

theorem ec24948_4418_1_816 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_746) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_136 d) :=
  ec24948_4418_1_196 ec24948_4418_1_746

theorem ec24948_4418_1_817 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_746 ec24948_4418_1_136 ec24948_4418_1_746 :=
  ec24948_4418_1_206 ec24948_4418_1_746

theorem ec24948_4418_1_819 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_137 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748

theorem ec24948_4418_1_821 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748

theorem ec24948_4418_1_826 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_746) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_136 d) :=
  ec24948_4418_1_194 ec24948_4418_1_746

theorem ec24948_4418_1_827 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_746 d t :=
  ec24948_4418_1_218 ec24948_4418_1_746

theorem ec24948_4418_1_829 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748 ec24948_4418_1_137 ec24948_4418_1_748 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748

theorem ec24948_4418_1_830 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_820 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_820 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_4418_1_820

theorem ec24948_4418_1_832 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_811 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_4418_1_811

theorem ec24948_4418_1_833 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_820 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_820 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_4418_1_820

theorem ec24948_4418_1_835 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_4418_1_811

theorem ec24948_4418_1_836 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_811 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_811 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_4418_1_811

@[reducible] noncomputable def ec24948_4418_1_851 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_485

@[reducible] noncomputable def ec24948_4418_1_853 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_485

@[reducible] noncomputable def ec24948_4418_1_862 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_513

@[reducible] noncomputable def ec24948_4418_1_867 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_513

@[reducible] noncomputable def ec24948_4418_1_871 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_524

@[reducible] noncomputable def ec24948_4418_1_873 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_524

@[reducible] noncomputable def ec24948_4418_1_880 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_539

@[reducible] noncomputable def ec24948_4418_1_884 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_539

@[reducible] noncomputable def ec24948_4418_1_893 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_563

@[reducible] noncomputable def ec24948_4418_1_896 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_563

@[reducible] noncomputable def ec24948_4418_1_901 :
    Nat :=
  ec24948_4418_1_618 ec24948_4418_1_586

@[reducible] noncomputable def ec24948_4418_1_903 :
    Nat :=
  ec24948_4418_1_619 ec24948_4418_1_586

theorem ec24948_4418_1_906 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_242 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g)

theorem ec24948_4418_1_907 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g)

theorem ec24948_4418_1_909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g) ec24948_4418_1_242 (ec24948_4418_1_846 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g)

theorem ec24948_4418_1_910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_242 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g)

theorem ec24948_4418_1_913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_908 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_908 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_908 g)

@[reducible] noncomputable def ec24948_4418_1_917 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_4418_1_903

theorem ec24948_4418_1_918 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_908 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_908 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_908 g)

theorem ec24948_4418_1_919 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_908 g)

theorem ec24948_4418_1_920 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_908 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_908 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_908 g)

theorem ec24948_4418_1_921 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_908 g)

@[reducible] noncomputable def ec24948_4418_1_922 :
    Nat :=
  Nat.add ec24948_4418_1_566 ec24948_4418_1_636

theorem ec24948_4418_1_926 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) ec24948_4418_1_313 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_4418_1_121)) (Nat.mul n ec24948_4418_1_313) :=
  ec24948_4418_1_810 ec24948_4418_1_121 ec24948_4418_1_313

theorem ec24948_4418_1_927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_878 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_878 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_130 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_225 (ec24948_4418_1_878 g)

theorem ec24948_4418_1_929 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_878 g) ec24948_4418_1_130 (ec24948_4418_1_878 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_234 (ec24948_4418_1_878 g)

theorem ec24948_4418_1_932 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_878 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_878 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_232 (ec24948_4418_1_878 g)

theorem ec24948_4418_1_935 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_878 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_878 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_130 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_238 (ec24948_4418_1_878 g)

theorem ec24948_4418_1_938 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 ec24948_4418_1_883 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 ec24948_4418_1_883 d t :=
  ec24948_4418_1_201 ec24948_4418_1_883

theorem ec24948_4418_1_939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 (ec24948_4418_1_888 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143 (ec24948_4418_1_888 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_143 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_202 (ec24948_4418_1_888 g)

theorem ec24948_4418_1_940 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 (ec24948_4418_1_888 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143 (ec24948_4418_1_888 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_143 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_217 (ec24948_4418_1_888 g)

theorem ec24948_4418_1_941 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 ec24948_4418_1_883 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143 ec24948_4418_1_883) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_143 d) :=
  ec24948_4418_1_217 ec24948_4418_1_883

theorem ec24948_4418_1_943 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 ec24948_4418_1_883 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143 ec24948_4418_1_883) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_143 d) :=
  ec24948_4418_1_202 ec24948_4418_1_883

theorem ec24948_4418_1_944 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 (ec24948_4418_1_888 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 (ec24948_4418_1_888 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_201 (ec24948_4418_1_888 g)

theorem ec24948_4418_1_945 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 (ec24948_4418_1_888 g) ec24948_4418_1_143 (ec24948_4418_1_888 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_210 (ec24948_4418_1_888 g)

theorem ec24948_4418_1_947 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 ec24948_4418_1_883 ec24948_4418_1_143 ec24948_4418_1_883 :=
  ec24948_4418_1_210 ec24948_4418_1_883

theorem ec24948_4418_1_948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_934 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_934 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_934 g)

theorem ec24948_4418_1_951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_949 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_949 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_949 g)

theorem ec24948_4418_1_953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_949 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_949 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_949 g)

theorem ec24948_4418_1_955 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_946 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_946 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_4418_1_946

theorem ec24948_4418_1_960 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_946 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_4418_1_946 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_4418_1_946

@[reducible] noncomputable def ec24948_4418_1_961 :
    Nat :=
  Nat.add ec24948_4418_1_724 ec24948_4418_1_542

@[reducible] noncomputable def ec24948_4418_1_983 :
    Nat :=
  Nat.add ec24948_4418_1_691 ec24948_4418_1_643

@[reducible] noncomputable def ec24948_4418_1_989 :
    Nat :=
  Nat.add ec24948_4418_1_640 ec24948_4418_1_714

@[reducible] noncomputable def ec24948_4418_1_991 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec24948_4418_1_983

@[reducible] noncomputable def ec24948_4418_1_994 :
    Nat :=
  Nat.add ec24948_4418_1_593 ec24948_4418_1_774

@[reducible] noncomputable def ec24948_4418_1_995 :
    Nat :=
  Nat.add ec24948_4418_1_620 ec24948_4418_1_763

@[reducible] noncomputable def ec24948_4418_1_999 :
    Nat :=
  Nat.add ec24948_4418_1_635 ec24948_4418_1_745

theorem ec24948_4418_1_1001 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_908 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) ec24948_4418_1_262 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_908 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_4418_1_121)) (Nat.mul n ec24948_4418_1_262) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_913 g ec24948_4418_1_121 ec24948_4418_1_262

@[reducible] noncomputable def ec24948_4418_1_1002 :
    Nat :=
  ec24948_4418_1_4 ec24948_4418_1_989

theorem ec24948_4418_1_1003 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24948_4418_1_580 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec24948_4418_1_460 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_4418_1_580 g) (ec24948_4418_1_460 g) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_4418_1_121 (ec24948_4418_1_460 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

theorem ec24948_4418_1_1005 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_975 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_975 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_232 (ec24948_4418_1_975 g)

@[reducible] noncomputable def ec24948_4418_1_1006 :
    Nat :=
  Nat.add ec24948_4418_1_720 ec24948_4418_1_694

@[reducible] noncomputable def ec24948_4418_1_1007 :
    Nat :=
  Nat.add ec24948_4418_1_755 ec24948_4418_1_651

theorem ec24948_4418_1_1008 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_975 g) ec24948_4418_1_130 (ec24948_4418_1_975 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_234 (ec24948_4418_1_975 g)

theorem ec24948_4418_1_1010 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_975 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_975 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_130 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_238 (ec24948_4418_1_975 g)

theorem ec24948_4418_1_1011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_975 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_975 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_130 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_225 (ec24948_4418_1_975 g)

theorem ec24948_4418_1_1016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1013 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1013 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_1013 g)

theorem ec24948_4418_1_1017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1013 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1013 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_1013 g)

@[reducible] noncomputable def ec24948_4418_1_1021 :
    Nat :=
  Nat.add ec24948_4418_1_701 ec24948_4418_1_743

@[reducible] noncomputable def ec24948_4418_1_1023 :
    Nat :=
  ec24948_4418_1_4 ec24948_4418_1_1006

@[reducible] noncomputable def ec24948_4418_1_1028 :
    Nat :=
  Nat.add ec24948_4418_1_784 ec24948_4418_1_647

@[reducible] noncomputable def ec24948_4418_1_1030 :
    Nat :=
  ec24948_4418_1_4 ec24948_4418_1_1021

@[reducible] noncomputable def ec24948_4418_1_1035 :
    Nat :=
  ec24948_4418_1_32 ec24948_4418_1_1028

@[reducible] noncomputable def ec24948_4418_1_1038 :
    Nat :=
  Nat.add ec24948_4418_1_742 ec24948_4418_1_755

theorem ec24948_4418_1_1047 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g) ec24948_4418_1_50 (ec24948_4418_1_478 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g) ec24948_4418_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_478 g) (ec24948_4418_1_617 g)

@[reducible] noncomputable def ec24948_4418_1_1055 :
    Nat :=
  ec24948_4418_1_4 ec24948_4418_1_1038

@[reducible] noncomputable def ec24948_4418_1_1061 :
    Nat :=
  Nat.add ec24948_4418_1_758 ec24948_4418_1_769

@[reducible] noncomputable def ec24948_4418_1_1064 :
    Nat :=
  Nat.add ec24948_4418_1_650 ec24948_4418_1_871

@[reducible] noncomputable def ec24948_4418_1_1069 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 163348479999)) ec24948_4418_1_1061

@[reducible] noncomputable def ec24948_4418_1_1075 :
    Nat :=
  ec24948_4418_1_32 ec24948_4418_1_1064

@[reducible] noncomputable def ec24948_4418_1_1085 :
    Nat :=
  Nat.add ec24948_4418_1_799 ec24948_4418_1_777

theorem ec24948_4418_1_1086 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_564 ec24948_4418_1_99 ec24948_4418_1_455 :=
  ec24948_4418_1_665 ec24948_4418_1_99 ec24948_4418_1_75 ec24948_4418_1_455 ec24948_4418_1_669

theorem ec24948_4418_1_1087 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562 ec24948_4418_1_94 ec24948_4418_1_459 :=
  ec24948_4418_1_655 ec24948_4418_1_94 ec24948_4418_1_76 ec24948_4418_1_459 ec24948_4418_1_658

@[reducible] noncomputable def ec24948_4418_1_1088 :
    Nat :=
  Nat.add ec24948_4418_1_778 ec24948_4418_1_794

theorem ec24948_4418_1_1090 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555 ec24948_4418_1_98 ec24948_4418_1_457 :=
  ec24948_4418_1_664 ec24948_4418_1_98 ec24948_4418_1_68 ec24948_4418_1_457 ec24948_4418_1_652

@[reducible] noncomputable def ec24948_4418_1_1097 :
    Nat :=
  ec24948_4418_1_32 ec24948_4418_1_1085

@[reducible] noncomputable def ec24948_4418_1_1099 :
    Nat :=
  ec24948_4418_1_32 ec24948_4418_1_1088

@[reducible] noncomputable def ec24948_4418_1_1102 :
    Nat :=
  Nat.add ec24948_4418_1_785 ec24948_4418_1_867

@[reducible] noncomputable def ec24948_4418_1_1106 :
    Nat :=
  ec24948_4418_1_32 ec24948_4418_1_1102

@[reducible] noncomputable def ec24948_4418_1_1113 :
    Nat :=
  Nat.add ec24948_4418_1_851 ec24948_4418_1_862

theorem ec24948_4418_1_1116 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626 ec24948_4418_1_56 ec24948_4418_1_270 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626 ec24948_4418_1_56 ec24948_4418_1_467 ec24948_4418_1_270 ec24948_4418_1_704

@[reducible] noncomputable def ec24948_4418_1_1142 :
    Nat :=
  Nat.add ec24948_4418_1_873 ec24948_4418_1_880

@[reducible] noncomputable def ec24948_4418_1_1153 :
    Nat :=
  Nat.add ec24948_4418_1_884 ec24948_4418_1_901

theorem ec24948_4418_1_1155 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_233 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g)

theorem ec24948_4418_1_1157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_233 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g)

theorem ec24948_4418_1_1158 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g) ec24948_4418_1_233 (ec24948_4418_1_1120 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g)

theorem ec24948_4418_1_1159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g)

theorem ec24948_4418_1_1160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1154 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1154 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_1154 g)

theorem ec24948_4418_1_1161 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_1154 g)

theorem ec24948_4418_1_1162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1154 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_4418_1_1154 g)

theorem ec24948_4418_1_1163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1154 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1154 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_1154 g)

theorem ec24948_4418_1_1164 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1154 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1154 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_1154 g)

theorem ec24948_4418_1_1165 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_1154 g)

theorem ec24948_4418_1_1179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_204 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g)

theorem ec24948_4418_1_1181 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_204 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g)

theorem ec24948_4418_1_1182 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g) ec24948_4418_1_204 (ec24948_4418_1_1152 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g)

theorem ec24948_4418_1_1185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g)

theorem ec24948_4418_1_1186 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_1184 g)

theorem ec24948_4418_1_1188 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1184 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1184 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_1184 g)

theorem ec24948_4418_1_1189 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_1184 g)

theorem ec24948_4418_1_1190 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1184 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1184 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_1184 g)

theorem ec24948_4418_1_1191 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1184 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1184 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_1184 g)

theorem ec24948_4418_1_1199 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706 ec24948_4418_1_155 ec24948_4418_1_556 :=
  ec24948_4418_1_791 ec24948_4418_1_155 ec24948_4418_1_76 ec24948_4418_1_556 ec24948_4418_1_796

theorem ec24948_4418_1_1208 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_746 ec24948_4418_1_99 ec24948_4418_1_625 :=
  ec24948_4418_1_827 ec24948_4418_1_99 ec24948_4418_1_76 ec24948_4418_1_625 ec24948_4418_1_817

theorem ec24948_4418_1_1209 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748 ec24948_4418_1_104 ec24948_4418_1_622 :=
  ec24948_4418_1_821 ec24948_4418_1_104 ec24948_4418_1_68 ec24948_4418_1_622 ec24948_4418_1_829

@[reducible] noncomputable def ec24948_4418_1_1211 :
    Nat :=
  Nat.add ec24948_4418_1_917 ec24948_4418_1_1007

@[reducible] noncomputable def ec24948_4418_1_1214 :
    Nat :=
  ec24948_4418_1_51 ec24948_4418_1_1211

theorem ec24948_4418_1_1218 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1184 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) ec24948_4418_1_350 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1184 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_4418_1_121)) (Nat.mul n ec24948_4418_1_350) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1190 g ec24948_4418_1_121 ec24948_4418_1_350

theorem ec24948_4418_1_1223 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562 ec24948_4418_1_48 ec24948_4418_1_286 :=
  ec24948_4418_1_655 ec24948_4418_1_48 ec24948_4418_1_63 ec24948_4418_1_286 ec24948_4418_1_1087

theorem ec24948_4418_1_1224 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555 ec24948_4418_1_49 ec24948_4418_1_306 :=
  ec24948_4418_1_664 ec24948_4418_1_49 ec24948_4418_1_74 ec24948_4418_1_306 ec24948_4418_1_1090

theorem ec24948_4418_1_1226 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_564 ec24948_4418_1_40 ec24948_4418_1_311 :=
  ec24948_4418_1_665 ec24948_4418_1_40 ec24948_4418_1_76 ec24948_4418_1_311 ec24948_4418_1_1086

@[reducible] noncomputable def ec24948_4418_1_1243 :
    Nat :=
  Nat.add ec24948_4418_1_991 ec24948_4418_1_1023

@[reducible] noncomputable def ec24948_4418_1_1244 :
    Nat :=
  Nat.add ec24948_4418_1_1113 ec24948_4418_1_813

@[reducible] noncomputable def ec24948_4418_1_1248 :
    Nat :=
  ec24948_4418_1_32 ec24948_4418_1_1244

@[reducible] noncomputable def ec24948_4418_1_1255 :
    Nat :=
  Nat.add ec24948_4418_1_1142 ec24948_4418_1_853

@[reducible] noncomputable def ec24948_4418_1_1256 :
    Nat :=
  ec24948_4418_1_32 ec24948_4418_1_1255

@[reducible] noncomputable def ec24948_4418_1_1257 :
    Nat :=
  Nat.add ec24948_4418_1_1069 ec24948_4418_1_1002

@[reducible] noncomputable def ec24948_4418_1_1258 :
    Nat :=
  Nat.add ec24948_4418_1_1030 ec24948_4418_1_1055

theorem ec24948_4418_1_1259 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g) ec24948_4418_1_141 (ec24948_4418_1_727 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_907 g ec24948_4418_1_141 ec24948_4418_1_63 (ec24948_4418_1_727 g) (ec24948_4418_1_909 g)

@[reducible] noncomputable def ec24948_4418_1_1263 :
    Nat :=
  Nat.add ec24948_4418_1_893 ec24948_4418_1_1153

@[reducible] noncomputable def ec24948_4418_1_1264 :
    Nat :=
  Nat.add ec24948_4418_1_1075 ec24948_4418_1_1035

@[reducible] noncomputable def ec24948_4418_1_1265 :
    Nat :=
  ec24948_4418_1_32 ec24948_4418_1_1263

@[reducible] noncomputable def ec24948_4418_1_1266 :
    Nat :=
  Nat.add ec24948_4418_1_1214 ec24948_4418_1_689

theorem ec24948_4418_1_1267 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_878 g) ec24948_4418_1_78 (ec24948_4418_1_634 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_932 g ec24948_4418_1_78 (ec24948_4418_1_440 g) (ec24948_4418_1_634 g) (ec24948_4418_1_929 g)

theorem ec24948_4418_1_1269 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 ec24948_4418_1_883 ec24948_4418_1_93 ec24948_4418_1_458 :=
  ec24948_4418_1_938 ec24948_4418_1_93 ec24948_4418_1_637 ec24948_4418_1_458 ec24948_4418_1_947

theorem ec24948_4418_1_1270 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 (ec24948_4418_1_888 g) ec24948_4418_1_93 (ec24948_4418_1_464 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_944 g ec24948_4418_1_93 ec24948_4418_1_637 (ec24948_4418_1_464 g) (ec24948_4418_1_945 g)

@[reducible] noncomputable def ec24948_4418_1_1283 :
    Nat :=
  Nat.add ec24948_4418_1_1097 ec24948_4418_1_1099

theorem ec24948_4418_1_1294 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706 ec24948_4418_1_84 ec24948_4418_1_456 :=
  ec24948_4418_1_791 ec24948_4418_1_84 ec24948_4418_1_74 ec24948_4418_1_456 ec24948_4418_1_1199

theorem ec24948_4418_1_1299 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_4418_1_136 ec24948_4418_1_746 ec24948_4418_1_40 ec24948_4418_1_311 :=
  ec24948_4418_1_827 ec24948_4418_1_40 ec24948_4418_1_467 ec24948_4418_1_311 ec24948_4418_1_1208

theorem ec24948_4418_1_1300 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748 ec24948_4418_1_26 ec24948_4418_1_314 :=
  ec24948_4418_1_821 ec24948_4418_1_26 ec24948_4418_1_467 ec24948_4418_1_314 ec24948_4418_1_1209

theorem ec24948_4418_1_1304 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_975 g) ec24948_4418_1_78 (ec24948_4418_1_634 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1005 g ec24948_4418_1_78 (ec24948_4418_1_602 g) (ec24948_4418_1_634 g) (ec24948_4418_1_1008 g)

theorem ec24948_4418_1_1323 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 ec24948_4418_1_883 ec24948_4418_1_12 ec24948_4418_1_265 :=
  ec24948_4418_1_938 ec24948_4418_1_12 ec24948_4418_1_77 ec24948_4418_1_265 ec24948_4418_1_1269

theorem ec24948_4418_1_1324 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_4418_1_143 (ec24948_4418_1_888 g) ec24948_4418_1_12 ec24948_4418_1_265 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_944 g ec24948_4418_1_12 (ec24948_4418_1_70 g) ec24948_4418_1_265 (ec24948_4418_1_1270 g)

theorem ec24948_4418_1_1327 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706 ec24948_4418_1_36 ec24948_4418_1_310 :=
  ec24948_4418_1_791 ec24948_4418_1_36 ec24948_4418_1_77 ec24948_4418_1_310 ec24948_4418_1_1294

theorem ec24948_4418_1_1328 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g) ec24948_4418_1_85 (ec24948_4418_1_601 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_907 g ec24948_4418_1_85 (ec24948_4418_1_70 g) (ec24948_4418_1_601 g) (ec24948_4418_1_1259 g)

@[reducible] noncomputable def ec24948_4418_1_1329 :
    Nat :=
  Nat.add ec24948_4418_1_1106 ec24948_4418_1_1256

theorem ec24948_4418_1_1331 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_878 g) ec24948_4418_1_43 ec24948_4418_1_301 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_932 g ec24948_4418_1_43 (ec24948_4418_1_476 g) ec24948_4418_1_301 (ec24948_4418_1_1267 g)

theorem ec24948_4418_1_1346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_237 (nat_lit 1)) :=
  ec24948_4418_1_790 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec24948_4418_1_1327

theorem ec24948_4418_1_1348 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_4418_1_130 (ec24948_4418_1_975 g) ec24948_4418_1_43 ec24948_4418_1_301 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1005 g ec24948_4418_1_43 (ec24948_4418_1_476 g) ec24948_4418_1_301 (ec24948_4418_1_1304 g)

@[reducible] noncomputable def ec24948_4418_1_1349 :
    Nat :=
  Nat.add ec24948_4418_1_1266 ec24948_4418_1_1243

@[reducible] noncomputable def ec24948_4418_1_1350 :
    Nat :=
  Nat.add ec24948_4418_1_1248 ec24948_4418_1_1265

@[reducible] noncomputable def ec24948_4418_1_1351 :
    Nat :=
  Nat.add ec24948_4418_1_1258 ec24948_4418_1_1257

theorem ec24948_4418_1_1353 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g) ec24948_4418_1_135 (ec24948_4418_1_1029 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1159 g ec24948_4418_1_135 ec24948_4418_1_467 (ec24948_4418_1_1029 g) (ec24948_4418_1_1158 g)

theorem ec24948_4418_1_1356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g) ec24948_4418_1_35 ec24948_4418_1_295 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_907 g ec24948_4418_1_35 (ec24948_4418_1_440 g) ec24948_4418_1_295 (ec24948_4418_1_1328 g)

theorem ec24948_4418_1_1358 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g) ec24948_4418_1_133 (ec24948_4418_1_1112 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1185 g ec24948_4418_1_133 ec24948_4418_1_75 (ec24948_4418_1_1112 g) (ec24948_4418_1_1182 g)

@[reducible] noncomputable def ec24948_4418_1_1359 :
    Nat :=
  Nat.add ec24948_4418_1_1283 ec24948_4418_1_1264

theorem ec24948_4418_1_1368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_240 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)

theorem ec24948_4418_1_1369 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_240 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)

theorem ec24948_4418_1_1381 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_242 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_906 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1397256)) (ec24948_4418_1_1356 g)

theorem ec24948_4418_1_1407 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g) ec24948_4418_1_95 (ec24948_4418_1_974 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1159 g ec24948_4418_1_95 ec24948_4418_1_164 (ec24948_4418_1_974 g) (ec24948_4418_1_1353 g)

theorem ec24948_4418_1_1414 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g) ec24948_4418_1_92 (ec24948_4418_1_968 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1185 g ec24948_4418_1_92 (ec24948_4418_1_602 g) (ec24948_4418_1_968 g) (ec24948_4418_1_1358 g)

@[reducible] noncomputable def ec24948_4418_1_1417 :
    Nat :=
  Nat.add ec24948_4418_1_1329 ec24948_4418_1_1350

theorem ec24948_4418_1_1420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)

theorem ec24948_4418_1_1421 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)

theorem ec24948_4418_1_1422 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)

theorem ec24948_4418_1_1423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)

theorem ec24948_4418_1_1424 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_1419 g T)

theorem ec24948_4418_1_1425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_4418_1_1419 g T)

theorem ec24948_4418_1_1426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_1419 g T)

theorem ec24948_4418_1_1427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_4418_1_1419 g T)

theorem ec24948_4418_1_1428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_4418_1_1419 g T)

theorem ec24948_4418_1_1429 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_4418_1_1419 g T)

theorem ec24948_4418_1_1430 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_1419 g T)

theorem ec24948_4418_1_1431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_1419 g T)

theorem ec24948_4418_1_1432 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_1419 g T)

theorem ec24948_4418_1_1437 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) ec24948_4418_1_121 ec24948_4418_1_623 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_4418_1_121) (Nat.mul n ec24948_4418_1_623) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1431 g T ec24948_4418_1_121 ec24948_4418_1_623

@[reducible] noncomputable def ec24948_4418_1_1438 :
    Nat :=
  Nat.add ec24948_4418_1_1349 ec24948_4418_1_1351

theorem ec24948_4418_1_1443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g) ec24948_4418_1_13 (ec24948_4418_1_898 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1159 g ec24948_4418_1_13 ec24948_4418_1_121 (ec24948_4418_1_898 g) (ec24948_4418_1_1407 g)

theorem ec24948_4418_1_1444 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g)) ec24948_4418_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_233 ec24948_4418_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1157 g ec24948_4418_1_13 ec24948_4418_1_121 (ec24948_4418_1_898 g) (ec24948_4418_1_1407 g)

theorem ec24948_4418_1_1447 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_204 ec24948_4418_1_3) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1181 g ec24948_4418_1_3 ec24948_4418_1_121 (ec24948_4418_1_899 g) (ec24948_4418_1_1414 g)

theorem ec24948_4418_1_1448 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g) ec24948_4418_1_3 (ec24948_4418_1_899 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1185 g ec24948_4418_1_3 ec24948_4418_1_121 (ec24948_4418_1_899 g) (ec24948_4418_1_1414 g)

@[reducible] noncomputable def ec24948_4418_1_1458 :
    Nat :=
  Nat.add ec24948_4418_1_1359 ec24948_4418_1_1417

theorem ec24948_4418_1_1504 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_4418_1_1500 g T a)

theorem ec24948_4418_1_1512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_4418_1_1500 g T a)

theorem ec24948_4418_1_1513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_4418_1_1500 g T a)

theorem ec24948_4418_1_1517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_586 (ec24948_4418_1_1409 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_586 (ec24948_4418_1_73 g) (ec24948_4418_1_1409 g T) (ec24948_4418_1_1422 g T)

theorem ec24948_4418_1_1518 :
    @LT.lt.{0} Real Real.instLT ec24948_4418_1_175 ec24948_4418_1_127 :=
  ec24948_4418_1_247 ec24948_4418_1_746 (ec24948_4418_1_514 ec24948_4418_1_526) ec24948_4418_1_175 ec24948_4418_1_127 ec24948_4418_1_281 (Nat.mul (nat_lit 100) ec24948_4418_1_338) (ec24948_4418_1_830 ec24948_4418_1_121 ec24948_4418_1_209 (nat_lit 69) (ec24948_4418_1_816 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec24948_4418_1_1299)) (ec24948_4418_1_833 ec24948_4418_1_76 ec24948_4418_1_338 (nat_lit 100) (ec24948_4418_1_826 ec24948_4418_1_99 ec24948_4418_1_76 ec24948_4418_1_625 ec24948_4418_1_817)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_4418_1_820 ec24948_4418_1_509 ec24948_4418_1_526 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_4418_1_820 ec24948_4418_1_175 ec24948_4418_1_480 ec24948_4418_1_277 ec24948_4418_1_333 (ec24948_4418_1_833 ec24948_4418_1_121 ec24948_4418_1_226 (nat_lit 69) (ec24948_4418_1_826 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec24948_4418_1_1299)) (ec24948_4418_1_830 ec24948_4418_1_467 ec24948_4418_1_278 (nat_lit 100) (ec24948_4418_1_816 ec24948_4418_1_40 ec24948_4418_1_467 ec24948_4418_1_311 ec24948_4418_1_1208)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_4418_1_820 ec24948_4418_1_494 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_4418_1_820 ec24948_4418_1_467 ec24948_4418_1_76 ec24948_4418_1_289 ec24948_4418_1_357 (ec24948_4418_1_826 ec24948_4418_1_40 ec24948_4418_1_467 ec24948_4418_1_311 ec24948_4418_1_1208) (ec24948_4418_1_816 ec24948_4418_1_99 ec24948_4418_1_76 ec24948_4418_1_625 ec24948_4418_1_817) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

theorem ec24948_4418_1_1522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_563 (ec24948_4418_1_1394 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_563 (ec24948_4418_1_384 g T) (ec24948_4418_1_1394 g T) (ec24948_4418_1_1517 g T)

theorem ec24948_4418_1_1526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_539 (ec24948_4418_1_1389 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_539 (ec24948_4418_1_116 T) (ec24948_4418_1_1389 g T) (ec24948_4418_1_1522 g T)

theorem ec24948_4418_1_1531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_524 (ec24948_4418_1_1382 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_524 (ec24948_4418_1_596 g) (ec24948_4418_1_1382 g T) (ec24948_4418_1_1526 g T)

theorem ec24948_4418_1_1534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_513 (ec24948_4418_1_1377 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_513 (ec24948_4418_1_72 g) (ec24948_4418_1_1377 g T) (ec24948_4418_1_1531 g T)

theorem ec24948_4418_1_1538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_485 (ec24948_4418_1_1354 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_485 (ec24948_4418_1_718 g T) (ec24948_4418_1_1354 g T) (ec24948_4418_1_1534 g T)

theorem ec24948_4418_1_1541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_469 (ec24948_4418_1_1332 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_469 (ec24948_4418_1_787 g T) (ec24948_4418_1_1332 g) (ec24948_4418_1_1538 g T)

theorem ec24948_4418_1_1544 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_797 (Nat.add ec24948_4418_1_613 ec24948_4418_1_994) (Bool.or Bool.true Bool.true) :=
  ec24948_4418_1_809 ec24948_4418_1_613 ec24948_4418_1_994 Bool.true Bool.true (ec24948_4418_1_802 ec24948_4418_1_583 Bool.true (nat_lit 12799) (ec24948_4418_1_805 ec24948_4418_1_175 ec24948_4418_1_127 ec24948_4418_1_346 ec24948_4418_1_454 (ec24948_4418_1_926 (nat_lit 69) ec24948_4418_1_1346) (ec24948_4418_1_807 ec24948_4418_1_76 ec24948_4418_1_426 (nat_lit 100) (ec24948_4418_1_789 ec24948_4418_1_155 ec24948_4418_1_76 ec24948_4418_1_556 ec24948_4418_1_796)) ec24948_4418_1_1518)) (ec24948_4418_1_809 ec24948_4418_1_593 ec24948_4418_1_774 Bool.true Bool.false (ec24948_4418_1_802 ec24948_4418_1_558 Bool.true (nat_lit 99) (ec24948_4418_1_805 ec24948_4418_1_165 ec24948_4418_1_124 ec24948_4418_1_365 ec24948_4418_1_414 (ec24948_4418_1_926 (nat_lit 20493) ec24948_4418_1_1346) (ec24948_4418_1_807 ec24948_4418_1_74 ec24948_4418_1_379 (nat_lit 1280) (ec24948_4418_1_789 ec24948_4418_1_84 ec24948_4418_1_74 ec24948_4418_1_456 ec24948_4418_1_1199)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555 (Nat.add ec24948_4418_1_544 ec24948_4418_1_543) ec24948_4418_1_165 ec24948_4418_1_124 (Nat.mul (nat_lit 20493) ec24948_4418_1_211) (Nat.mul (nat_lit 1280) ec24948_4418_1_318) (ec24948_4418_1_670 ec24948_4418_1_121 ec24948_4418_1_211 (nat_lit 20493) (ec24948_4418_1_661 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec24948_4418_1_1224)) (ec24948_4418_1_681 ec24948_4418_1_74 ec24948_4418_1_318 (nat_lit 1280) (ec24948_4418_1_660 ec24948_4418_1_49 ec24948_4418_1_74 ec24948_4418_1_306 ec24948_4418_1_1090)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_4418_1_657 ec24948_4418_1_544 ec24948_4418_1_543 Bool.true Bool.false (ec24948_4418_1_680 ec24948_4418_1_522 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_4418_1_657 ec24948_4418_1_165 ec24948_4418_1_115 ec24948_4418_1_308 ec24948_4418_1_399 (ec24948_4418_1_681 ec24948_4418_1_121 ec24948_4418_1_205 (nat_lit 20493) (ec24948_4418_1_660 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec24948_4418_1_1224)) (ec24948_4418_1_670 ec24948_4418_1_68 ec24948_4418_1_347 (nat_lit 12800) (ec24948_4418_1_661 ec24948_4418_1_98 ec24948_4418_1_68 ec24948_4418_1_457 ec24948_4418_1_652)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748 (Nat.add ec24948_4418_1_529 ec24948_4418_1_565) ec24948_4418_1_165 ec24948_4418_1_115 (Nat.mul (nat_lit 20493) ec24948_4418_1_213) (Nat.mul (nat_lit 12800) ec24948_4418_1_341) (ec24948_4418_1_832 ec24948_4418_1_121 ec24948_4418_1_213 (nat_lit 20493) (ec24948_4418_1_815 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec24948_4418_1_1300)) (ec24948_4418_1_835 ec24948_4418_1_68 ec24948_4418_1_341 (nat_lit 12800) (ec24948_4418_1_819 ec24948_4418_1_104 ec24948_4418_1_68 ec24948_4418_1_622 ec24948_4418_1_829)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_4418_1_811 ec24948_4418_1_529 ec24948_4418_1_565 Bool.true Bool.false (ec24948_4418_1_836 ec24948_4418_1_498 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_4418_1_811 ec24948_4418_1_175 ec24948_4418_1_480 ec24948_4418_1_299 ec24948_4418_1_360 (ec24948_4418_1_835 ec24948_4418_1_121 ec24948_4418_1_208 (nat_lit 69) (ec24948_4418_1_819 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec24948_4418_1_1300)) (ec24948_4418_1_832 ec24948_4418_1_467 ec24948_4418_1_291 (nat_lit 100) (ec24948_4418_1_815 ec24948_4418_1_26 ec24948_4418_1_467 ec24948_4418_1_314 ec24948_4418_1_1209)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec24948_4418_1_836 ec24948_4418_1_541 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec24948_4418_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24948_4418_1_467) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24948_4418_1_68) ec24948_4418_1_334 ec24948_4418_1_391 (ec24948_4418_1_835 ec24948_4418_1_467 ec24948_4418_1_309 (nat_lit 594) (ec24948_4418_1_819 ec24948_4418_1_26 ec24948_4418_1_467 ec24948_4418_1_314 ec24948_4418_1_1209)) (ec24948_4418_1_832 ec24948_4418_1_68 ec24948_4418_1_345 (nat_lit 256) (ec24948_4418_1_815 ec24948_4418_1_104 ec24948_4418_1_68 ec24948_4418_1_622 ec24948_4418_1_829)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec24948_4418_1_680 ec24948_4418_1_515 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_4418_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_4418_1_68) ec24948_4418_1_74 ec24948_4418_1_377 ec24948_4418_1_283 (ec24948_4418_1_681 ec24948_4418_1_68 ec24948_4418_1_336 (nat_lit 10) (ec24948_4418_1_660 ec24948_4418_1_98 ec24948_4418_1_68 ec24948_4418_1_457 ec24948_4418_1_652)) (ec24948_4418_1_661 ec24948_4418_1_49 ec24948_4418_1_74 ec24948_4418_1_306 ec24948_4418_1_1090) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec24948_4418_1_802 ec24948_4418_1_753 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_4418_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24948_4418_1_113 ec24948_4418_1_74) ec24948_4418_1_77 ec24948_4418_1_597 ec24948_4418_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec24948_4418_1_797 ec24948_4418_1_113 ec24948_4418_1_74 ec24948_4418_1_444 ec24948_4418_1_393 (ec24948_4418_1_810 ec24948_4418_1_76 ec24948_4418_1_412 (nat_lit 10) (ec24948_4418_1_790 ec24948_4418_1_155 ec24948_4418_1_76 ec24948_4418_1_556 ec24948_4418_1_796)) (ec24948_4418_1_790 ec24948_4418_1_84 ec24948_4418_1_74 ec24948_4418_1_456 ec24948_4418_1_1199)) (ec24948_4418_1_789 ec24948_4418_1_36 ec24948_4418_1_77 ec24948_4418_1_310 ec24948_4418_1_1294) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

theorem ec24948_4418_1_1549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (ec24948_4418_1_723 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 ec24948_4418_1_445) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T ec24948_4418_1_445 (ec24948_4418_1_723 g) (ec24948_4418_1_1298 g) (ec24948_4418_1_1541 g T)

theorem ec24948_4418_1_1550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_723 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 ec24948_4418_1_445) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T ec24948_4418_1_445 (ec24948_4418_1_723 g) (ec24948_4418_1_1298 g) (ec24948_4418_1_1541 g T)

theorem ec24948_4418_1_1554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_445 (ec24948_4418_1_1298 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_445 (ec24948_4418_1_723 g) (ec24948_4418_1_1298 g) (ec24948_4418_1_1541 g T)

theorem ec24948_4418_1_1556 :
    @LT.lt.{0} Real Real.instLT ec24948_4418_1_186 ec24948_4418_1_129 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706 (Nat.add ec24948_4418_1_613 ec24948_4418_1_994) ec24948_4418_1_186 ec24948_4418_1_129 (Nat.mul (nat_lit 5865) ec24948_4418_1_287) (Nat.mul (nat_lit 256) ec24948_4418_1_335) (ec24948_4418_1_807 ec24948_4418_1_121 ec24948_4418_1_287 (nat_lit 5865) (ec24948_4418_1_789 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec24948_4418_1_1327)) (ec24948_4418_1_810 ec24948_4418_1_77 ec24948_4418_1_335 (nat_lit 256) (ec24948_4418_1_790 ec24948_4418_1_36 ec24948_4418_1_77 ec24948_4418_1_310 ec24948_4418_1_1294)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec24948_4418_1_1544

theorem ec24948_4418_1_1563 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (ec24948_4418_1_747 g) ec24948_4418_1_777 → @Eq.{1} Real (ec24948_4418_1_747 g) (ec24948_4418_1_723 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_799 ec24948_4418_1_777) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1427 g T (ec24948_4418_1_723 g) (ec24948_4418_1_747 g) ec24948_4418_1_799 ec24948_4418_1_777 (ec24948_4418_1_1550 g T)

theorem ec24948_4418_1_1564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (ec24948_4418_1_747 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 ec24948_4418_1_429) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T ec24948_4418_1_429 (ec24948_4418_1_747 g) (ec24948_4418_1_1252 g) (ec24948_4418_1_1554 g T)

theorem ec24948_4418_1_1565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_429 (ec24948_4418_1_1252 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_429 (ec24948_4418_1_747 g) (ec24948_4418_1_1252 g) (ec24948_4418_1_1554 g T)

theorem ec24948_4418_1_1566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_747 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 ec24948_4418_1_429) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T ec24948_4418_1_429 (ec24948_4418_1_747 g) (ec24948_4418_1_1252 g) (ec24948_4418_1_1554 g T)

theorem ec24948_4418_1_1567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_596 g) (ec24948_4418_1_116 T))) (Nat.add ec24948_4418_1_873 ec24948_4418_1_880) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1425 g T (ec24948_4418_1_596 g) (ec24948_4418_1_116 T) ec24948_4418_1_873 ec24948_4418_1_880 (ec24948_4418_1_1421 g T ec24948_4418_1_524 (ec24948_4418_1_596 g) (ec24948_4418_1_1382 g T) (ec24948_4418_1_1526 g T)) (ec24948_4418_1_1421 g T ec24948_4418_1_539 (ec24948_4418_1_116 T) (ec24948_4418_1_1389 g T) (ec24948_4418_1_1522 g T))

theorem ec24948_4418_1_1575 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_946 (Nat.add ec24948_4418_1_269 ec24948_4418_1_371) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_4418_1_946 ec24948_4418_1_186 ec24948_4418_1_129 ec24948_4418_1_269 ec24948_4418_1_371 (ec24948_4418_1_960 ec24948_4418_1_121 ec24948_4418_1_195 (nat_lit 5865) (ec24948_4418_1_943 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec24948_4418_1_1323)) (ec24948_4418_1_955 ec24948_4418_1_77 ec24948_4418_1_315 (nat_lit 256) (ec24948_4418_1_941 ec24948_4418_1_12 ec24948_4418_1_77 ec24948_4418_1_265 ec24948_4418_1_1269)) ec24948_4418_1_1556

theorem ec24948_4418_1_1577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_4418_1_384 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_116 T) (ec24948_4418_1_73 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_893 ec24948_4418_1_1153) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_4418_1_1419 g T) (ec24948_4418_1_384 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_116 T) (ec24948_4418_1_73 g)) ec24948_4418_1_893 ec24948_4418_1_1153 (ec24948_4418_1_1421 g T ec24948_4418_1_563 (ec24948_4418_1_384 g T) (ec24948_4418_1_1394 g T) (ec24948_4418_1_1517 g T)) (ec24948_4418_1_1428 g T (ec24948_4418_1_116 T) (ec24948_4418_1_73 g) ec24948_4418_1_884 ec24948_4418_1_901 (ec24948_4418_1_1423 g T ec24948_4418_1_539 (ec24948_4418_1_116 T) (ec24948_4418_1_1389 g T) (ec24948_4418_1_1522 g T)) (ec24948_4418_1_1423 g T ec24948_4418_1_586 (ec24948_4418_1_73 g) (ec24948_4418_1_1409 g T) (ec24948_4418_1_1422 g T)))

theorem ec24948_4418_1_1578 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_946 ec24948_4418_1_531 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_946 (Nat.add ec24948_4418_1_506 ec24948_4418_1_531) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_4418_1_946 ec24948_4418_1_506 ec24948_4418_1_531 Bool.true Bool.false ec24948_4418_1_1575

theorem ec24948_4418_1_1580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (ec24948_4418_1_72 g) ec24948_4418_1_867 → @LE.le.{0} Real Real.instLE (ec24948_4418_1_747 g) (ec24948_4418_1_72 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_785 ec24948_4418_1_867) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1429 g T (ec24948_4418_1_747 g) (ec24948_4418_1_72 g) ec24948_4418_1_785 ec24948_4418_1_867 (ec24948_4418_1_1566 g T)

theorem ec24948_4418_1_1581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_385 (ec24948_4418_1_1216 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_385 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1216 g) (ec24948_4418_1_1565 g T)

theorem ec24948_4418_1_1582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 ec24948_4418_1_385) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T ec24948_4418_1_385 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1216 g) (ec24948_4418_1_1565 g T)

theorem ec24948_4418_1_1583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 ec24948_4418_1_385) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T ec24948_4418_1_385 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1216 g) (ec24948_4418_1_1565 g T)

theorem ec24948_4418_1_1590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (ec24948_4418_1_718 g T) ec24948_4418_1_853 → @Eq.{1} Real (ec24948_4418_1_718 g T) (ec24948_4418_1_674 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1142 ec24948_4418_1_853) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1427 g T (ec24948_4418_1_674 g T) (ec24948_4418_1_718 g T) ec24948_4418_1_1142 ec24948_4418_1_853 (ec24948_4418_1_1567 g T)

theorem ec24948_4418_1_1593 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_4418_1_946 (Nat.add ec24948_4418_1_506 ec24948_4418_1_531) (Bool.or Bool.true Bool.false) :=
  ec24948_4418_1_1578 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_4418_1_946 ec24948_4418_1_503 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_4418_1_946 ec24948_4418_1_77 ec24948_4418_1_637 ec24948_4418_1_279 ec24948_4418_1_352 (ec24948_4418_1_943 ec24948_4418_1_12 ec24948_4418_1_77 ec24948_4418_1_265 ec24948_4418_1_1269) (ec24948_4418_1_941 ec24948_4418_1_93 ec24948_4418_1_637 ec24948_4418_1_458 ec24948_4418_1_947) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec24948_4418_1_610 Bool.false (nat_lit 10000000000) (nat_lit 1) ec24948_4418_1_540)))

theorem ec24948_4418_1_1596 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 100000) ec24948_4418_1_771) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1430 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_771 (nat_lit 100000) (ec24948_4418_1_1582 g T)

theorem ec24948_4418_1_1597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 300) ec24948_4418_1_769) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1431 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_769 (nat_lit 300) (ec24948_4418_1_1583 g T)

theorem ec24948_4418_1_1598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_349 (ec24948_4418_1_1193 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_349 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1193 g) (ec24948_4418_1_1581 g T)

theorem ec24948_4418_1_1599 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 ec24948_4418_1_349) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T ec24948_4418_1_349 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1193 g) (ec24948_4418_1_1581 g T)

theorem ec24948_4418_1_1600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 ec24948_4418_1_349) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T ec24948_4418_1_349 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1193 g) (ec24948_4418_1_1581 g T)

theorem ec24948_4418_1_1613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_65 g))) ec24948_4418_1_784 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_4418_1_1419 g T) (ec24948_4418_1_65 g) ec24948_4418_1_784 (ec24948_4418_1_1597 g T)

theorem ec24948_4418_1_1614 :
    @LT.lt.{0} Real Real.instLT ec24948_4418_1_186 ec24948_4418_1_663 :=
  ec24948_4418_1_246 ec24948_4418_1_883 (Nat.add ec24948_4418_1_506 ec24948_4418_1_531) ec24948_4418_1_186 ec24948_4418_1_663 ec24948_4418_1_282 (Nat.mul (nat_lit 256) ec24948_4418_1_362) (ec24948_4418_1_955 ec24948_4418_1_121 ec24948_4418_1_207 (nat_lit 5865) (ec24948_4418_1_941 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec24948_4418_1_1323)) (ec24948_4418_1_960 ec24948_4418_1_637 ec24948_4418_1_362 (nat_lit 256) (ec24948_4418_1_943 ec24948_4418_1_93 ec24948_4418_1_637 ec24948_4418_1_458 ec24948_4418_1_947)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec24948_4418_1_1593

theorem ec24948_4418_1_1615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (ec24948_4418_1_723 g) ec24948_4418_1_794 → @Eq.{1} Real (ec24948_4418_1_723 g) (ec24948_4418_1_71 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_778 ec24948_4418_1_794) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1427 g T (ec24948_4418_1_71 g) (ec24948_4418_1_723 g) ec24948_4418_1_778 ec24948_4418_1_794 (ec24948_4418_1_1596 g T)

theorem ec24948_4418_1_1617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) ec24948_4418_1_178 ec24948_4418_1_651 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_178) (Nat.add ec24948_4418_1_755 ec24948_4418_1_651) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1428 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_178 ec24948_4418_1_755 ec24948_4418_1_651 (ec24948_4418_1_1600 g T)

theorem ec24948_4418_1_1618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_769 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_758 ec24948_4418_1_769) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1429 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_758 ec24948_4418_1_769 (ec24948_4418_1_1599 g T)

theorem ec24948_4418_1_1619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 ec24948_4418_1_284) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T ec24948_4418_1_284 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1150 g) (ec24948_4418_1_1598 g T)

theorem ec24948_4418_1_1620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 ec24948_4418_1_284) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T ec24948_4418_1_284 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1150 g) (ec24948_4418_1_1598 g T)

theorem ec24948_4418_1_1621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_284 (ec24948_4418_1_1150 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_284 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1150 g) (ec24948_4418_1_1598 g T)

theorem ec24948_4418_1_1630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (ec24948_4418_1_553 g) ec24948_4418_1_647 → @Eq.{1} Real (ec24948_4418_1_553 g) (ec24948_4418_1_107 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_784 ec24948_4418_1_647) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1427 g T (ec24948_4418_1_107 g) (ec24948_4418_1_553 g) ec24948_4418_1_784 ec24948_4418_1_647 (ec24948_4418_1_1613 g T)

theorem ec24948_4418_1_1633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_755 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_742 ec24948_4418_1_755) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1429 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_742 ec24948_4418_1_755 (ec24948_4418_1_1619 g T)

theorem ec24948_4418_1_1634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_949 g) (Nat.add ec24948_4418_1_269 ec24948_4418_1_392) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_949 g) ec24948_4418_1_186 ec24948_4418_1_663 ec24948_4418_1_269 ec24948_4418_1_392 (ec24948_4418_1_951 g ec24948_4418_1_121 ec24948_4418_1_195 (nat_lit 5865) (ec24948_4418_1_939 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec24948_4418_1_1324 g))) (ec24948_4418_1_953 g ec24948_4418_1_637 ec24948_4418_1_352 (nat_lit 256) (ec24948_4418_1_940 g ec24948_4418_1_93 ec24948_4418_1_637 (ec24948_4418_1_464 g) (ec24948_4418_1_945 g))) ec24948_4418_1_1614

theorem ec24948_4418_1_1635 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_228 (ec24948_4418_1_992 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_228 ec24948_4418_1_610 (ec24948_4418_1_992 g) (ec24948_4418_1_1621 g T)

theorem ec24948_4418_1_1636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_610) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 ec24948_4418_1_228) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T ec24948_4418_1_228 ec24948_4418_1_610 (ec24948_4418_1_992 g) (ec24948_4418_1_1621 g T)

theorem ec24948_4418_1_1637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) ec24948_4418_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 ec24948_4418_1_228) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T ec24948_4418_1_228 ec24948_4418_1_610 (ec24948_4418_1_992 g) (ec24948_4418_1_1621 g T)

theorem ec24948_4418_1_1639 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_949 g) ec24948_4418_1_533 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_949 g) (Nat.add ec24948_4418_1_521 ec24948_4418_1_533) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_949 g) ec24948_4418_1_521 ec24948_4418_1_533 Bool.true Bool.false (ec24948_4418_1_1634 g)

theorem ec24948_4418_1_1645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 ec24948_4418_1_149) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T ec24948_4418_1_149 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_950 g) (ec24948_4418_1_1635 g T)

theorem ec24948_4418_1_1646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 ec24948_4418_1_149) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T ec24948_4418_1_149 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_950 g) (ec24948_4418_1_1635 g T)

theorem ec24948_4418_1_1647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_149 (ec24948_4418_1_950 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_149 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_950 g) (ec24948_4418_1_1635 g T)

theorem ec24948_4418_1_1648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_694 → @LE.le.{0} Real Real.instLE ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_720 ec24948_4418_1_694) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1429 g T ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_720 ec24948_4418_1_694 (ec24948_4418_1_1636 g T)

theorem ec24948_4418_1_1656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_718 g T) (ec24948_4418_1_72 g))) (Nat.add ec24948_4418_1_851 ec24948_4418_1_862) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1425 g T (ec24948_4418_1_718 g T) (ec24948_4418_1_72 g) ec24948_4418_1_851 ec24948_4418_1_862 (ec24948_4418_1_1421 g T ec24948_4418_1_485 (ec24948_4418_1_718 g T) (ec24948_4418_1_1354 g T) (ec24948_4418_1_1534 g T)) (ec24948_4418_1_1421 g T ec24948_4418_1_513 (ec24948_4418_1_72 g) (ec24948_4418_1_1377 g T) (ec24948_4418_1_1531 g T))

theorem ec24948_4418_1_1662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_108 (ec24948_4418_1_736 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_108 ec24948_4418_1_467 (ec24948_4418_1_736 g) (ec24948_4418_1_1647 g T)

theorem ec24948_4418_1_1663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_467) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 ec24948_4418_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T ec24948_4418_1_108 ec24948_4418_1_467 (ec24948_4418_1_736 g) (ec24948_4418_1_1647 g T)

theorem ec24948_4418_1_1664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) ec24948_4418_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 ec24948_4418_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T ec24948_4418_1_108 ec24948_4418_1_467 (ec24948_4418_1_736 g) (ec24948_4418_1_1647 g T)

theorem ec24948_4418_1_1665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_743 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_701 ec24948_4418_1_743) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1429 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_701 ec24948_4418_1_743 (ec24948_4418_1_1645 g T)

theorem ec24948_4418_1_1667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (ec24948_4418_1_553 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 ec24948_4418_1_23) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T ec24948_4418_1_23 (ec24948_4418_1_553 g) ec24948_4418_1_317 (ec24948_4418_1_1662 g T)

theorem ec24948_4418_1_1668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_553 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 ec24948_4418_1_23) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T ec24948_4418_1_23 (ec24948_4418_1_553 g) ec24948_4418_1_317 (ec24948_4418_1_1662 g T)

theorem ec24948_4418_1_1669 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) ec24948_4418_1_23 ec24948_4418_1_317 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1420 g T ec24948_4418_1_23 (ec24948_4418_1_553 g) ec24948_4418_1_317 (ec24948_4418_1_1662 g T)

theorem ec24948_4418_1_1670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec24948_4418_1_467) (Nat.mul (nat_lit 1) ec24948_4418_1_683) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1431 g T ec24948_4418_1_467 ec24948_4418_1_683 (nat_lit 1) (ec24948_4418_1_1664 g T)

theorem ec24948_4418_1_1671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_4418_1_467)) (Nat.mul (nat_lit 100) ec24948_4418_1_684) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1430 g T ec24948_4418_1_467 ec24948_4418_1_684 (nat_lit 100) (ec24948_4418_1_1663 g T)

theorem ec24948_4418_1_1676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (ec24948_4418_1_787 g T) ec24948_4418_1_813 → @Eq.{1} Real (ec24948_4418_1_787 g T) (ec24948_4418_1_764 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1113 ec24948_4418_1_813) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1427 g T (ec24948_4418_1_764 g T) (ec24948_4418_1_787 g T) ec24948_4418_1_1113 ec24948_4418_1_813 (ec24948_4418_1_1656 g T)

theorem ec24948_4418_1_1678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) ec24948_4418_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_605 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1423 g T (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6533939202269007769300)) (ec24948_4418_1_1669 g T)

theorem ec24948_4418_1_1679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_605 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1421 g T (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6533939202269007769300)) (ec24948_4418_1_1669 g T)

theorem ec24948_4418_1_1681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) ec24948_4418_1_185 ec24948_4418_1_643 → @LT.lt.{0} Real Real.instLT ec24948_4418_1_480 ec24948_4418_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_691 ec24948_4418_1_643) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1432 g T ec24948_4418_1_480 ec24948_4418_1_185 ec24948_4418_1_691 ec24948_4418_1_643 (ec24948_4418_1_1671 g T)

theorem ec24948_4418_1_1682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (ec24948_4418_1_596 g) ec24948_4418_1_871 → @Eq.{1} Real (ec24948_4418_1_596 g) (ec24948_4418_1_553 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_650 ec24948_4418_1_871) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1427 g T (ec24948_4418_1_553 g) (ec24948_4418_1_596 g) ec24948_4418_1_650 ec24948_4418_1_871 (ec24948_4418_1_1668 g T)

theorem ec24948_4418_1_1687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec24948_4418_1_121) (Nat.mul (nat_lit 1048576) ec24948_4418_1_623) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1437 g T (nat_lit 1048576) (ec24948_4418_1_1678 g T)

theorem ec24948_4418_1_1688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec24948_4418_1_121) (Nat.mul (nat_lit 70) ec24948_4418_1_623) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1437 g T (nat_lit 70) (ec24948_4418_1_1678 g T)

theorem ec24948_4418_1_1689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_4418_1_121)) (Nat.mul (nat_lit 10000000000) ec24948_4418_1_630) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1430 g T ec24948_4418_1_121 ec24948_4418_1_630 (nat_lit 10000000000) (ec24948_4418_1_1679 g T)

theorem ec24948_4418_1_1692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add (nat_lit 0) ec24948_4418_1_623) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1432 g T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 (nat_lit 0) ec24948_4418_1_623 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_4418_1_1419 g T)) (ec24948_4418_1_1678 g T)

theorem ec24948_4418_1_1693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add (nat_lit 0) ec24948_4418_1_623) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1692 g T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec24948_4418_1_1697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec24948_4418_1_747 g) (ec24948_4418_1_72 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_785 ec24948_4418_1_867) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1580 g T (ec24948_4418_1_1423 g T ec24948_4418_1_513 (ec24948_4418_1_72 g) (ec24948_4418_1_1377 g T) (ec24948_4418_1_1531 g T))

theorem ec24948_4418_1_1699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) ec24948_4418_1_610 ec24948_4418_1_714 → @Eq.{1} Real ec24948_4418_1_610 ec24948_4418_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_640 ec24948_4418_1_714) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1427 g T ec24948_4418_1_192 ec24948_4418_1_610 ec24948_4418_1_640 ec24948_4418_1_714 (ec24948_4418_1_1689 g T)

theorem ec24948_4418_1_1704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 1633484799749972638719)) ec24948_4418_1_649) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_649 Bool.true (nat_lit 1633484799749972638719) (ec24948_4418_1_1693 g T)

theorem ec24948_4418_1_1714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_4418_1_718 g T) (ec24948_4418_1_674 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1142 ec24948_4418_1_853) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1590 g T (ec24948_4418_1_1423 g T ec24948_4418_1_485 (ec24948_4418_1_718 g T) (ec24948_4418_1_1354 g T) (ec24948_4418_1_1534 g T))

theorem ec24948_4418_1_1718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_384 g T) ec24948_4418_1_486) (Nat.add ec24948_4418_1_896 ec24948_4418_1_702) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1428 g T (ec24948_4418_1_384 g T) ec24948_4418_1_486 ec24948_4418_1_896 ec24948_4418_1_702 (ec24948_4418_1_1423 g T ec24948_4418_1_563 (ec24948_4418_1_384 g T) (ec24948_4418_1_1394 g T) (ec24948_4418_1_1517 g T)) (ec24948_4418_1_1670 g T)

theorem ec24948_4418_1_1726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_4418_1_747 g) (ec24948_4418_1_723 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_799 ec24948_4418_1_777) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1563 g T (ec24948_4418_1_1564 g T)

theorem ec24948_4418_1_1737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_4418_1_596 g) (ec24948_4418_1_553 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_650 ec24948_4418_1_871) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1682 g T (ec24948_4418_1_1423 g T ec24948_4418_1_524 (ec24948_4418_1_596 g) (ec24948_4418_1_1382 g T) (ec24948_4418_1_1526 g T))

theorem ec24948_4418_1_1744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_787 g T)) (ec24948_4418_1_619 ec24948_4418_1_469) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6533939202269007769300) ec24948_4418_1_605 (Nat.add (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) (Nat.mul (Nat.succ n) (Nat.add (ec24948_4418_1_619 ec24948_4418_1_469) (Nat.add ec24948_4418_1_896 ec24948_4418_1_702))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) Bool.true → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_642 g T) (ec24948_4418_1_787 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T) (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) (ec24948_4418_1_642 g T) (ec24948_4418_1_787 g T) (Nat.add ec24948_4418_1_896 ec24948_4418_1_702) (ec24948_4418_1_619 ec24948_4418_1_469) (ec24948_4418_1_1718 g T)

theorem ec24948_4418_1_1745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_4418_1_723 g) (ec24948_4418_1_71 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_778 ec24948_4418_1_794) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1615 g T (ec24948_4418_1_1549 g T)

theorem ec24948_4418_1_1761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_758 ec24948_4418_1_769) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1618 g T (ec24948_4418_1_1583 g T)

theorem ec24948_4418_1_1762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_758 ec24948_4418_1_769) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1761 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec24948_4418_1_1768 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_4418_1_787 g T) (ec24948_4418_1_764 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1113 ec24948_4418_1_813) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1676 g T (ec24948_4418_1_1423 g T ec24948_4418_1_469 (ec24948_4418_1_787 g T) (ec24948_4418_1_1332 g) (ec24948_4418_1_1538 g T))

theorem ec24948_4418_1_1770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 163348479999)) ec24948_4418_1_1061) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1061 Bool.false (nat_lit 163348479999) (ec24948_4418_1_1762 g T)

theorem ec24948_4418_1_1778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1002 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1069 ec24948_4418_1_1002) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1069 ec24948_4418_1_1002 Bool.false Bool.false (ec24948_4418_1_1770 g T)

theorem ec24948_4418_1_1779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_742 ec24948_4418_1_755) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1633 g T (ec24948_4418_1_1600 g T)

theorem ec24948_4418_1_1780 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_742 ec24948_4418_1_755) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1779 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.KR_order g)

theorem ec24948_4418_1_1788 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 163348479974)) ec24948_4418_1_1038) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1038 Bool.false (nat_lit 163348479974) (ec24948_4418_1_1780 g T)

theorem ec24948_4418_1_1800 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_701 ec24948_4418_1_743) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1665 g T (ec24948_4418_1_1620 g T)

theorem ec24948_4418_1_1801 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_701 ec24948_4418_1_743) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1800 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g)

theorem ec24948_4418_1_1810 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 163348479974)) ec24948_4418_1_1021) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1021 Bool.false (nat_lit 163348479974) (ec24948_4418_1_1801 g T)

theorem ec24948_4418_1_1811 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_720 ec24948_4418_1_694) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1648 g T (ec24948_4418_1_1646 g T)

theorem ec24948_4418_1_1813 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_720 ec24948_4418_1_694) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1811 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec24948_4418_1_1819 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_4418_1_553 g) (ec24948_4418_1_107 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_784 ec24948_4418_1_647) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1630 g T (ec24948_4418_1_1667 g T)

theorem ec24948_4418_1_1823 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 163348479974)) ec24948_4418_1_1006) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1006 Bool.false (nat_lit 163348479974) (ec24948_4418_1_1813 g T)

theorem ec24948_4418_1_1824 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1055 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1030 ec24948_4418_1_1055) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1030 ec24948_4418_1_1055 Bool.false Bool.false (ec24948_4418_1_1810 g T)

theorem ec24948_4418_1_1828 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1419 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_178) (Nat.add ec24948_4418_1_755 ec24948_4418_1_651) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1617 g T (ec24948_4418_1_1687 g T)

theorem ec24948_4418_1_1841 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6533939202269007769300) ec24948_4418_1_605 (Nat.add (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) (Nat.mul (Nat.succ n) (Nat.add (ec24948_4418_1_619 ec24948_4418_1_469) (Nat.add ec24948_4418_1_896 ec24948_4418_1_702))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) Bool.true → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_642 g T) (ec24948_4418_1_787 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1744 g T (ec24948_4418_1_1421 g T ec24948_4418_1_469 (ec24948_4418_1_787 g T) (ec24948_4418_1_1332 g) (ec24948_4418_1_1538 g T))

theorem ec24948_4418_1_1842 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6533939202269007769300) ec24948_4418_1_605 (Nat.add (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) (Nat.mul (Nat.succ (nat_lit 1638399)) (Nat.add (ec24948_4418_1_619 ec24948_4418_1_469) (Nat.add ec24948_4418_1_896 ec24948_4418_1_702))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) Bool.true → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_642 g T) (ec24948_4418_1_787 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1841 g T (nat_lit 1638399)

theorem ec24948_4418_1_1843 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)) (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) Bool.true → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_642 g T) (ec24948_4418_1_787 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1842 g T (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_4418_1_1847 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_4418_1_610 ec24948_4418_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_640 ec24948_4418_1_714) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1699 g T (ec24948_4418_1_1637 g T)

theorem ec24948_4418_1_1848 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_640 ec24948_4418_1_714) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1847 g T ec24948_4418_1_956

theorem ec24948_4418_1_1854 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 163348479974)) ec24948_4418_1_989) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_989 Bool.false (nat_lit 163348479974) (ec24948_4418_1_1848 g T)

theorem ec24948_4418_1_1862 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_73 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_178) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_917 ec24948_4418_1_1007) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1432 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_73 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_178) ec24948_4418_1_917 ec24948_4418_1_1007 (ec24948_4418_1_1430 g T (ec24948_4418_1_73 g) ec24948_4418_1_903 (nat_lit 65536) (ec24948_4418_1_1421 g T ec24948_4418_1_586 (ec24948_4418_1_73 g) (ec24948_4418_1_1409 g T) (ec24948_4418_1_1422 g T))) (ec24948_4418_1_1828 g T)

theorem ec24948_4418_1_1864 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT ec24948_4418_1_480 ec24948_4418_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_691 ec24948_4418_1_643) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1681 g T (ec24948_4418_1_1688 g T)

theorem ec24948_4418_1_1865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_691 ec24948_4418_1_643) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1864 g T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec24948_4418_1_1871 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 16383)) ec24948_4418_1_983) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_983 Bool.true (nat_lit 16383) (ec24948_4418_1_1865 g T)

theorem ec24948_4418_1_1905 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_991 ec24948_4418_1_1023) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_991 ec24948_4418_1_1023 Bool.true Bool.false (ec24948_4418_1_1871 g T)

theorem ec24948_4418_1_2010 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1030 ec24948_4418_1_1055) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1824 g T (ec24948_4418_1_1788 g T)

theorem ec24948_4418_1_2019 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1258 ec24948_4418_1_1257) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1258 ec24948_4418_1_1257 Bool.false Bool.false (ec24948_4418_1_2010 g T)

theorem ec24948_4418_1_2023 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1069 ec24948_4418_1_1002) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1778 g T (ec24948_4418_1_1854 g T)

theorem ec24948_4418_1_2054 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_991 ec24948_4418_1_1023) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1905 g T (ec24948_4418_1_1823 g T)

theorem ec24948_4418_1_2140 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1258 ec24948_4418_1_1257) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_2019 g T (ec24948_4418_1_2023 g T)

theorem ec24948_4418_1_2258 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_240 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1368 g T a

theorem ec24948_4418_1_2259 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T)) → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_2248 g T) (ec24948_4418_1_2253 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec24948_4418_1_2253 g T a) (ec24948_4418_1_2248 g T) h

theorem ec24948_5651_1_15 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

theorem ec24948_5651_1_51 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

theorem ec24948_5651_1_97 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec24948_5651_1_52 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_52 g)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_52 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec24948_5651_1_52 g))) (And (@LT.lt.{0} Real Real.instLT (ec24948_5651_1_52 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec24948_5651_1_52 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_52 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec24948_5651_1_52 g))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_52 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec24948_5651_1_52 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec24948_5651_1_52 g)

theorem ec24948_5651_1_122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec24948_5651_1_52 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_52 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_5651_1_97 g).1

@[reducible] noncomputable def ec24948_5651_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_102

@[reducible] noncomputable def ec24948_5651_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_104

@[reducible] noncomputable def ec24948_5651_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_104

@[reducible] noncomputable def ec24948_5651_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_102

@[reducible] noncomputable def ec24948_5651_1_153 :
    Nat :=
  ec24948_5651_1_142 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_156 :
    Nat :=
  ec24948_5651_1_132 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_158 :
    Nat :=
  ec24948_5651_1_135 (nat_lit 1)

theorem ec24948_5651_1_181 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec24948_5651_1_131 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_131) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_131

@[reducible] noncomputable def ec24948_5651_1_184 :
    Nat :=
  ec24948_5651_1_130 ec24948_5651_1_63

@[reducible] noncomputable def ec24948_5651_1_197 :
    Nat :=
  ec24948_5651_1_142 ec24948_5651_1_63

@[reducible] noncomputable def ec24948_5651_1_216 :
    Nat :=
  Nat.mul (nat_lit 4) ec24948_5651_1_184

@[reducible] noncomputable def ec24948_5651_1_225 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5651_1_197

theorem ec24948_5651_1_244 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5651_1_98)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5651_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec24948_5651_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5651_1_98) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5651_1_98 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec24948_5651_1_257 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5651_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec24948_5651_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_5651_1_244 g).2.1

theorem ec24948_5651_1_259 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_254 g T) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_254 g T) y) b → @Eq.{1} Real x y → @Eq.{1} Real a b :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec24948_5651_1_254 g T)

@[reducible] noncomputable def ec24948_5651_1_266 :
    Nat :=
  ec24948_5651_1_57 ec24948_5651_1_225

theorem ec24948_5651_1_290 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec24948_5651_1_273 g)) (ec24948_5651_1_273 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec24948_5651_1_273 g)

theorem ec24948_5651_1_293 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec24948_5651_1_174 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_5651_1_174 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

theorem ec24948_5651_1_309 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226) b) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5651_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226

@[reducible] noncomputable def ec24948_5651_1_328 :
    Nat :=
  Nat.add ec24948_5651_1_216 ec24948_5651_1_153

theorem ec24948_5651_1_349 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_306 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_306 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_5651_1_306 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_5651_1_306 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_306 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_306 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_306 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_306 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_306 g) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_306 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_306 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_306 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

theorem ec24948_5651_1_403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_52 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_317 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec24948_5651_1_52 g) (ec24948_5651_1_317 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale_S g)

theorem ec24948_5651_1_458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_102 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g)

theorem ec24948_5651_1_459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_102 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g)

theorem ec24948_5651_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g) ec24948_5651_1_102 (ec24948_5651_1_425 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g)

theorem ec24948_5651_1_513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24948_5651_1_324 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec24948_5651_1_140 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_5651_1_324 g) (ec24948_5651_1_140 g) Bool.false (nat_lit 1) (nat_lit 0) (ec24948_5651_1_159 (ec24948_5651_1_140 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

theorem ec24948_5651_1_550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_548 g T) (ec24948_5651_1_548 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec24948_5651_1_548 g T)

theorem ec24948_5651_1_557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T) ec24948_5651_1_104 (ec24948_5651_1_527 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T)

theorem ec24948_5651_1_584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_433 g T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_408 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_433 g T) → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_408 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_5651_1_433 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_408 g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_5651_1_433 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_408 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_433 g T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_408 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_433 g T) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_408 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_433 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_408 g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_433 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_408 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_433 g T) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_433 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_408 g) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_408 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_433 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_408 g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_433 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_408 g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)

theorem ec24948_5651_1_588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_560 g) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec24948_5651_1_560 g)) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5651_1_22 (ec24948_5651_1_560 g)

theorem ec24948_5651_1_598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec24948_5651_1_586 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_586 g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec24948_5651_1_586 g)

theorem ec24948_5651_1_600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec24948_5651_1_339 (ec24948_5651_1_456 g)) (ec24948_5651_1_456 g) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_341 (ec24948_5651_1_456 g) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

theorem ec4053_686_1_737 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_520 (Nat.add ec4053_686_1_333 ec4053_686_1_336) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_686_1_520 ec4053_686_1_333 ec4053_686_1_336 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec4053_686_1_520 ec4053_686_1_110 ec4053_686_1_74 ec4053_686_1_209 ec4053_686_1_261 (ec4053_686_1_528 ec4053_686_1_81 ec4053_686_1_136 (nat_lit 2125) (ec4053_686_1_518 (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec4053_686_1_670)) (ec4053_686_1_532 ec4053_686_1_31 ec4053_686_1_240 (nat_lit 64) (ec4053_686_1_516 ec4053_686_1_42 ec4053_686_1_31 ec4053_686_1_446 ec4053_686_1_517)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408 (Nat.add ec4053_686_1_347 ec4053_686_1_548) ec4053_686_1_110 ec4053_686_1_74 (Nat.mul (nat_lit 2125) ec4053_686_1_206) (Nat.mul (nat_lit 64) ec4053_686_1_246) (ec4053_686_1_460 ec4053_686_1_81 ec4053_686_1_206 (nat_lit 2125) (ec4053_686_1_453 (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec4053_686_1_666)) (ec4053_686_1_461 ec4053_686_1_31 ec4053_686_1_246 (nat_lit 64) (ec4053_686_1_457 ec4053_686_1_23 ec4053_686_1_31 ec4053_686_1_198 ec4053_686_1_651)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec4053_686_1_458 ec4053_686_1_347 ec4053_686_1_548 Bool.false Bool.false (ec4053_686_1_462 ec4053_686_1_329 Bool.false (nat_lit 639) (ec4053_686_1_463 ec4053_686_1_81 ec4053_686_1_29 ec4053_686_1_196 ec4053_686_1_259 ec4053_686_1_676 (ec4053_686_1_453 ec4053_686_1_57 ec4053_686_1_29 ec4053_686_1_291 ec4053_686_1_620) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec4053_686_1_81 ec4053_686_1_301 ec4053_686_1_29 ec4053_686_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec4053_686_1_29 ec4053_686_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec4053_686_1_458 ec4053_686_1_362 ec4053_686_1_437 Bool.false Bool.false (ec4053_686_1_463 ec4053_686_1_121 ec4053_686_1_72 ec4053_686_1_243 ec4053_686_1_284 (ec4053_686_1_461 ec4053_686_1_81 ec4053_686_1_196 (nat_lit 1485) ec4053_686_1_676) (ec4053_686_1_460 ec4053_686_1_28 ec4053_686_1_274 (nat_lit 64) (ec4053_686_1_453 ec4053_686_1_101 ec4053_686_1_28 ec4053_686_1_352 ec4053_686_1_456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354 (Nat.add ec4053_686_1_345 ec4053_686_1_349) ec4053_686_1_121 ec4053_686_1_72 (Nat.mul (nat_lit 1485) ec4053_686_1_156) (Nat.mul (nat_lit 64) ec4053_686_1_189) (ec4053_686_1_397 ec4053_686_1_81 ec4053_686_1_156 (nat_lit 1485) (ec4053_686_1_385 (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec4053_686_1_633)) (ec4053_686_1_400 ec4053_686_1_28 ec4053_686_1_189 (nat_lit 64) (ec4053_686_1_384 ec4053_686_1_2 ec4053_686_1_28 ec4053_686_1_194 ec4053_686_1_591)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_686_1_389 ec4053_686_1_345 ec4053_686_1_349 Bool.false Bool.false (ec4053_686_1_398 ec4053_686_1_326 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec4053_686_1_389 ec4053_686_1_124 ec4053_686_1_84 ec4053_686_1_211 ec4053_686_1_260 (ec4053_686_1_400 ec4053_686_1_81 ec4053_686_1_151 (nat_lit 297) (ec4053_686_1_384 (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec4053_686_1_633)) (ec4053_686_1_397 ec4053_686_1_30 ec4053_686_1_241 (nat_lit 128) (ec4053_686_1_385 ec4053_686_1_58 ec4053_686_1_30 ec4053_686_1_288 ec4053_686_1_388)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424 (Nat.add ec4053_686_1_315 ec4053_686_1_341) ec4053_686_1_124 ec4053_686_1_84 (Nat.mul (nat_lit 297) ec4053_686_1_131) (Nat.mul (nat_lit 128) ec4053_686_1_234) (ec4053_686_1_478 ec4053_686_1_81 ec4053_686_1_131 (nat_lit 297) (ec4053_686_1_472 (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec4053_686_1_653)) (ec4053_686_1_481 ec4053_686_1_30 ec4053_686_1_234 (nat_lit 128) (ec4053_686_1_474 ec4053_686_1_65 ec4053_686_1_30 ec4053_686_1_374 ec4053_686_1_466)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_686_1_473 ec4053_686_1_315 ec4053_686_1_341 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_686_1_473 ec4053_686_1_296 Bool.false (nat_lit 593) (ec4053_686_1_480 ec4053_686_1_81 ec4053_686_1_301 ec4053_686_1_150 ec4053_686_1_195 (ec4053_686_1_474 (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec4053_686_1_653) (ec4053_686_1_472 ec4053_686_1_13 ec4053_686_1_301 ec4053_686_1_184 ec4053_686_1_626) ec4053_686_1_490)) (ec4053_686_1_480 ec4053_686_1_314 ec4053_686_1_85 ec4053_686_1_242 ec4053_686_1_257 (ec4053_686_1_481 ec4053_686_1_301 ec4053_686_1_204 (nat_lit 594) (ec4053_686_1_474 ec4053_686_1_13 ec4053_686_1_301 ec4053_686_1_184 ec4053_686_1_626)) (ec4053_686_1_478 ec4053_686_1_30 ec4053_686_1_231 (nat_lit 256) (ec4053_686_1_472 ec4053_686_1_65 ec4053_686_1_30 ec4053_686_1_374 ec4053_686_1_466)) ec4053_686_1_222))))) (ec4053_686_1_398 ec4053_686_1_330 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4053_686_1_389 ec4053_686_1_69 ec4053_686_1_28 ec4053_686_1_263 ec4053_686_1_182 (ec4053_686_1_400 ec4053_686_1_30 ec4053_686_1_227 (nat_lit 10) (ec4053_686_1_384 ec4053_686_1_58 ec4053_686_1_30 ec4053_686_1_288 ec4053_686_1_388)) (ec4053_686_1_385 ec4053_686_1_2 ec4053_686_1_28 ec4053_686_1_194 ec4053_686_1_591) ec4053_686_1_112))))) (ec4053_686_1_462 ec4053_686_1_428 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4053_686_1_449 ec4053_686_1_201 ec4053_686_1_31 ec4053_686_1_367 ec4053_686_1_223 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec4053_686_1_449 ec4053_686_1_83 ec4053_686_1_28 ec4053_686_1_273 ec4053_686_1_271 (ec4053_686_1_461 ec4053_686_1_29 ec4053_686_1_255 (nat_lit 10) (ec4053_686_1_457 ec4053_686_1_57 ec4053_686_1_29 ec4053_686_1_291 ec4053_686_1_620)) (ec4053_686_1_457 ec4053_686_1_101 ec4053_686_1_28 ec4053_686_1_352 ec4053_686_1_456)) (ec4053_686_1_453 ec4053_686_1_23 ec4053_686_1_31 ec4053_686_1_198 ec4053_686_1_651) ec4053_686_1_214)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_686_1_520 ec4053_686_1_320 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4053_686_1_520 ec4053_686_1_31 ec4053_686_1_379 ec4053_686_1_239 ec4053_686_1_191 (ec4053_686_1_518 ec4053_686_1_42 ec4053_686_1_31 ec4053_686_1_446 ec4053_686_1_517) (ec4053_686_1_516 ec4053_686_1_11 ec4053_686_1_379 ec4053_686_1_180 ec4053_686_1_645) ec4053_686_1_508))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


