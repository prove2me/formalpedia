-- Prove2me | Definitions.hex_66.hex_df.Def_OAIQ844VE297
-- name    : OAIQ844VE297
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:12:40.561325+00:00
-- url     : https://prove2.me/theorems/66df11bd-06c9-5bab-aa92-3f80dad466aa
-- title:
--   Definitions bundle OAIQ844VE297 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 818 declarations of OpenAI's Lean: 805 definitions and 13 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1830`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1832`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1833`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1834`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1835`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1836`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1837`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1838`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1843`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1857`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1858`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1859`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1862`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1863`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1869`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1881`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1884`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1885`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1886`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1887`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1892`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1895`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1896`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1898`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1899`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1900`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1901`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1902`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1905`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_2193` and 765 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE277`, `OAIQ844VE281`, `OAIQ844VE282` and `OAIQ844VE283` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE304`, `OAIQ844VE306`, `OAIQ844VE308`, `OAIQ844VE309`, `OAIQ844VE310`, `OAIQ844VE311` and `OAIQ844VE312`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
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
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
import Definitions.hex_69.hex_84.Def_OAIQ844VE281
import Definitions.hex_89.hex_d4.Def_OAIQ844VE282
import Definitions.hex_b6.hex_9e.Def_OAIQ844VE283

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_631 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @MulHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0))))) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_318 B K H a p ec_h0))) (ec73929_5836_1_397 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_583 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_5836_1_706 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @MulHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0))))) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_318 B K H a p ec_h0))) (ec73929_5836_1_397 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_631 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_5836_1_762 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @MulHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0))))) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_318 B K H a p ec_h0))) (ec73929_5836_1_397 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_706 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_5836_1_804 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @MulHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0))))) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_318 B K H a p ec_h0))) (ec73929_5836_1_397 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_762 B K H a p ec_h0

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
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
theorem ec27162_7006_1_2245 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1550 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_910 ec27162_7006_1_866) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2039 A D κ H c B K S (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1550 A D κ H c B K S) ec27162_7006_1_910 ec27162_7006_1_866 (ec27162_7006_1_2033 A D κ H c B K S ec27162_7006_1_527 (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1910 A D κ H c B K S) (ec27162_7006_1_2165 A D κ H c B K S)) (ec27162_7006_1_2036 A D κ H c B K S ec27162_7006_1_327 (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1476 A D κ H c S) (ec27162_7006_1_2188 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2254 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_910 ec27162_7006_1_866) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2245 A D κ H c B K S (ec27162_7006_1_1892 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2284 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1549 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_863 ec27162_7006_1_877) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2039 A D κ H c B K S (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1549 A D κ H c B K S) ec27162_7006_1_863 ec27162_7006_1_877 (ec27162_7006_1_2033 A D κ H c B K S ec27162_7006_1_327 (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1476 A D κ H c S) (ec27162_7006_1_2188 A D κ H c B K S)) (ec27162_7006_1_2036 A D κ H c B K S ec27162_7006_1_450 (ec27162_7006_1_1549 A D κ H c B K S) (ec27162_7006_1_1808 A D κ H c B K S) (ec27162_7006_1_2179 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2285 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 1)) ec27162_7006_1_1333) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2040 A D κ H c B K S ec27162_7006_1_1333 Bool.false (nat_lit 1) (ec27162_7006_1_2254 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2305 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) ec27162_7006_1_1426 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1356 ec27162_7006_1_1426) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2038 A D κ H c B K S ec27162_7006_1_1356 ec27162_7006_1_1426 Bool.false Bool.false (ec27162_7006_1_2285 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2355 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_863 ec27162_7006_1_877) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2284 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec27162_7006_1_1533 A D κ H c B K S) (ec27162_7006_1_1532 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec27162_7006_1_662 A D κ H c S) (ec27162_7006_1_1437 H B K) (ec27162_7006_1_1436 H B K) (ec27162_7006_1_1533 A D κ H c B K S) (ec27162_7006_1_1532 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec27162_7006_1_786 A D κ H c S (ec27162_7006_1_1437 H B K)) (ec27162_7006_1_1533 A D κ H c B K S) (ec27162_7006_1_1604 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec27162_7006_1_662 A D κ H c S) (ec27162_7006_1_1437 H B K) (ec27162_7006_1_873 A D κ H c S) (ec27162_7006_1_1479 H B K) (ec27162_7006_1_1604 A D κ H c B K S) (ec27162_7006_1_686 A D κ H c S) (ec27162_7006_1_1438 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec27162_7006_1_662 A D κ H c S) ec27162_7006_1_157 (ec27162_7006_1_1479 H B K) (ec27162_7006_1_1479 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec27162_7006_1_1479 H B K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec27162_7006_1_1437 H B K) (ec27162_7006_1_662 A D κ H c S) (ec27162_7006_1_1479 H B K) (ec27162_7006_1_873 A D κ H c S) (ec27162_7006_1_1604 A D κ H c B K S) (ec27162_7006_1_1438 H B K) (ec27162_7006_1_686 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec27162_7006_1_662 A D κ H c S) (ec27162_7006_1_1479 H B K) ec27162_7006_1_157 (ec27162_7006_1_1479 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec27162_7006_1_1479 H B K))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec27162_7006_1_1532 A D κ H c B K S)) (ec27162_7006_1_1344 H B K)))

omit g in
theorem ec27162_7006_1_2380 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 1)) ec27162_7006_1_1313) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2040 A D κ H c B K S ec27162_7006_1_1313 Bool.false (nat_lit 1) (ec27162_7006_1_2355 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2402 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) ec27162_7006_1_1489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1346 ec27162_7006_1_1489) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2038 A D κ H c B K S ec27162_7006_1_1346 ec27162_7006_1_1489 Bool.false Bool.false (ec27162_7006_1_2380 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2483 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1356 ec27162_7006_1_1426) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2305 A D κ H c B K S (ec27162_7006_1_2040 A D κ H c B K S ec27162_7006_1_1398 Bool.false (nat_lit 1) (ec27162_7006_1_2039 A D κ H c B K S (ec27162_7006_1_1446 H B K) (ec27162_7006_1_1434 H B K) ec27162_7006_1_946 ec27162_7006_1_969 (ec27162_7006_1_2033 A D κ H c B K S ec27162_7006_1_606 (ec27162_7006_1_1446 H B K) (ec27162_7006_1_1946 A D κ H c B K S) (ec27162_7006_1_2151 A D κ H c B K S)) (ec27162_7006_1_2036 A D κ H c B K S ec27162_7006_1_661 (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1970 A D κ H c B K S) (ec27162_7006_1_2032 A D κ H c B K S)) (ec27162_7006_1_1374 H B K)))

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

@[reducible] noncomputable def ec24948_3334_1_1830 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_731) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_731 (ec24948_3334_1_1299 g a A) (ec24948_3334_1_1816 g a A)

@[reducible] noncomputable def ec24948_3334_1_1832 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1444 g T A (ec24948_3334_1_1819 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1833 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1444 g T A (ec24948_3334_1_1820 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1834 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_743) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_743 ec24948_3334_1_87 (ec24948_3334_1_1830 g a A)

@[reducible] noncomputable def ec24948_3334_1_1835 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1368 g T A) (ec24948_3334_1_1823 g T a)

@[reducible] noncomputable def ec24948_3334_1_1836 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1441 g T A (ec24948_3334_1_1825 g T a)

@[reducible] noncomputable def ec24948_3334_1_1837 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1441 g T A (ec24948_3334_1_1824 g T a)

@[reducible] noncomputable def ec24948_3334_1_1838 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_753) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_753 (ec24948_3334_1_1059 g a A) (ec24948_3334_1_1828 g a A)

@[reducible] noncomputable def ec24948_3334_1_1843 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)

@[reducible] noncomputable def ec24948_3334_1_1857 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_742) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_742 (ec24948_3334_1_1299 g a A) (ec24948_3334_1_1829 g a A)

@[reducible] noncomputable def ec24948_3334_1_1858 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1257 g T (ec24948_3334_1_1833 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1859 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1257 g T (ec24948_3334_1_1832 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1862 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_754) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_754 ec24948_3334_1_87 (ec24948_3334_1_1857 g a A)

@[reducible] noncomputable def ec24948_3334_1_1863 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_769) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_769 (ec24948_3334_1_1069 g a A) (ec24948_3334_1_1838 g a A)

@[reducible] noncomputable def ec24948_3334_1_1869 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)

@[reducible] noncomputable def ec24948_3334_1_1881 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_791) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_791 (ec24948_3334_1_504 g) (ec24948_3334_1_1863 g a A)

@[reducible] noncomputable def ec24948_3334_1_1884 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1597 g T A) (ec24948_3334_1_1835 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1885 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1616 g T A (ec24948_3334_1_1837 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1886 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1616 g T A (ec24948_3334_1_1836 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1887 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_801) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_801 (ec24948_3334_1_322 g a A) (ec24948_3334_1_1881 g a A)

@[reducible] noncomputable def ec24948_3334_1_1892 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_816) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_816 (ec24948_3334_1_90 g) (ec24948_3334_1_1887 g a A)

@[reducible] noncomputable def ec24948_3334_1_1895 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_849) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_849 ec24948_3334_1_92 (ec24948_3334_1_1892 g a A)

@[reducible] noncomputable def ec24948_3334_1_1896 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1367 g T A) (ec24948_3334_1_1884 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1898 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1444 g T A (ec24948_3334_1_1885 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1899 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1444 g T A (ec24948_3334_1_1886 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1900 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1257 g T (ec24948_3334_1_1898 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1901 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1257 g T (ec24948_3334_1_1899 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1902 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_874) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_874 (ec24948_3334_1_1299 g a A) (ec24948_3334_1_1895 g a A)

@[reducible] noncomputable def ec24948_3334_1_1905 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)

@[reducible] noncomputable def ec24948_3334_1_2183 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_91 (ec24948_3334_1_79 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g i))

@[reducible] noncomputable def ec24948_3334_1_2184 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_170 (ec24948_3334_1_2183 g i) ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_2185 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 (ec24948_3334_1_2183 g i) ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_2186 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_2185 g i ec24948_3334_1_295

@[reducible] noncomputable def ec24948_3334_1_2187 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_2185 g i ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_2188 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_386 (ec24948_3334_1_2184 g i) (ec24948_3334_1_1283 g)

@[reducible] noncomputable def ec24948_3334_1_2189 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_411 (ec24948_3334_1_2187 g i)

@[reducible] noncomputable def ec24948_3334_1_2190 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_170 (ec24948_3334_1_2184 g i) (ec24948_3334_1_859 g)

@[reducible] noncomputable def ec24948_3334_1_2191 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_2189 g i ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_2192 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_411 (ec24948_3334_1_2186 g i) (ec24948_3334_1_1581 g)

@[reducible] noncomputable def ec24948_3334_1_2193 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_2189 g i (ec24948_3334_1_1142 g)

@[reducible] noncomputable def ec24948_3334_1_2195 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_2189 g i (ec24948_3334_1_1585 g)

@[reducible] noncomputable def ec24948_3334_1_2196 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_554 (ec24948_3334_1_2191 g i)

@[reducible] noncomputable def ec24948_3334_1_2197 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_554 (ec24948_3334_1_2193 g i)

@[reducible] noncomputable def ec24948_3334_1_2198 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_386 (ec24948_3334_1_724 g) (ec24948_3334_1_2190 g i)

@[reducible] noncomputable def ec24948_3334_1_2199 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_3334_1_554 (ec24948_3334_1_2195 g i)

@[reducible] noncomputable def ec24948_3334_1_2759 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1114 g a A

@[reducible] noncomputable def ec24948_3334_1_2761 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1286 g a A

@[reducible] noncomputable def ec24948_3334_1_2764 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1059 g a A

@[reducible] noncomputable def ec24948_4418_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_20 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a

@[reducible] noncomputable def ec24948_4418_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_65 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec24948_4418_1_66 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 390) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec24948_4418_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_4418_1_70 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_4418_1_71 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec24948_4418_1_72 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec24948_4418_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec24948_4418_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_4418_1_43

@[reducible] noncomputable def ec24948_4418_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_14

@[reducible] noncomputable def ec24948_4418_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_4418_1_50

@[reducible] noncomputable def ec24948_4418_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_4418_1_36

@[reducible] noncomputable def ec24948_4418_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_4418_1_35

@[reducible] noncomputable def ec24948_4418_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec24948_4418_1_42

@[reducible] noncomputable def ec24948_4418_1_89 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_4418_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_4418_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec24948_4418_1_40

@[reducible] noncomputable def ec24948_4418_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_16

@[reducible] noncomputable def ec24948_4418_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec24948_4418_1_27

@[reducible] noncomputable def ec24948_4418_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_4418_1_3

@[reducible] noncomputable def ec24948_4418_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_4418_1_12

@[reducible] noncomputable def ec24948_4418_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) ec24948_4418_1_48

@[reducible] noncomputable def ec24948_4418_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_4418_1_13

@[reducible] noncomputable def ec24948_4418_1_96 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_4418_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_4418_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec24948_4418_1_0

@[reducible] noncomputable def ec24948_4418_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec24948_4418_1_49

@[reducible] noncomputable def ec24948_4418_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_4418_1_40

@[reducible] noncomputable def ec24948_4418_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_17

@[reducible] noncomputable def ec24948_4418_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_66 g)

@[reducible] noncomputable def ec24948_4418_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec24948_4418_1_26

@[reducible] noncomputable def ec24948_4418_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec24948_4418_1_56

@[reducible] noncomputable def ec24948_4418_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_4418_1_0

@[reducible] noncomputable def ec24948_4418_1_107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_65 g)

@[reducible] noncomputable def ec24948_4418_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_23

@[reducible] noncomputable def ec24948_4418_1_110 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_4418_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_4418_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec24948_4418_1_12

@[reducible] noncomputable def ec24948_4418_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec24948_4418_1_70 g)

@[reducible] noncomputable def ec24948_4418_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_4418_1_78

@[reducible] noncomputable def ec24948_4418_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) ec24948_4418_1_94

@[reducible] noncomputable def ec24948_4418_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_4418_1_92

@[reducible] noncomputable def ec24948_4418_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_4418_1_95

@[reducible] noncomputable def ec24948_4418_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_4418_1_99

@[reducible] noncomputable def ec24948_4418_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec24948_4418_1_104

@[reducible] noncomputable def ec24948_4418_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_90

@[reducible] noncomputable def ec24948_4418_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_100

@[reducible] noncomputable def ec24948_4418_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_4418_1_85

@[reducible] noncomputable def ec24948_4418_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_79

@[reducible] noncomputable def ec24948_4418_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_4418_1_93

@[reducible] noncomputable def ec24948_4418_1_144 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_4418_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_4418_1_99) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec24948_4418_1_99

@[reducible] noncomputable def ec24948_4418_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec24948_4418_1_98

@[reducible] noncomputable def ec24948_4418_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_108

@[reducible] noncomputable def ec24948_4418_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec24948_4418_1_88

@[reducible] noncomputable def ec24948_4418_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec24948_4418_1_91

@[reducible] noncomputable def ec24948_4418_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_4418_1_84

@[reducible] noncomputable def ec24948_4418_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_4418_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_4418_1_106

@[reducible] noncomputable def ec24948_4418_1_161 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_4418_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_4418_1_78) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) ec24948_4418_1_78

@[reducible] noncomputable def ec24948_4418_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_140

@[reducible] noncomputable def ec24948_4418_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_4418_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_4418_1_143

@[reducible] noncomputable def ec24948_4418_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_4418_1_133

@[reducible] noncomputable def ec24948_4418_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_4418_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_4418_1_136

@[reducible] noncomputable def ec24948_4418_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_138

@[reducible] noncomputable def ec24948_4418_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_142

@[reducible] noncomputable def ec24948_4418_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_149

@[reducible] noncomputable def ec24948_4418_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_4418_1_135

@[reducible] noncomputable def ec24948_4418_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_4418_1_155

@[reducible] noncomputable def ec24948_4418_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec24948_4418_1_150

@[reducible] noncomputable def ec24948_4418_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_4418_1_141

@[reducible] noncomputable def ec24948_4418_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_4418_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_4418_1_130

@[reducible] noncomputable def ec24948_4418_1_265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec24948_4418_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec24948_4418_1_272 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_224

@[reducible] noncomputable def ec24948_4418_1_275 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec24948_4418_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_228

@[reducible] noncomputable def ec24948_4418_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_198

@[reducible] noncomputable def ec24948_4418_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1752))

@[reducible] noncomputable def ec24948_4418_1_288 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec24948_4418_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1397256))

@[reducible] noncomputable def ec24948_4418_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_223

@[reducible] noncomputable def ec24948_4418_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 261121638530664628236))

@[reducible] noncomputable def ec24948_4418_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028))

@[reducible] noncomputable def ec24948_4418_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 261357568130760048668))

@[reducible] noncomputable def ec24948_4418_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 202661880325395441691027046400))

@[reducible] noncomputable def ec24948_4418_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec24948_4418_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec24948_4418_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec24948_4418_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec24948_4418_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6533939202269007769300))

@[reducible] noncomputable def ec24948_4418_1_326 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_4418_1_160 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_20 g a)

@[reducible] noncomputable def ec24948_4418_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_145 (ec24948_4418_1_60 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec24948_4418_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_284

@[reducible] noncomputable def ec24948_4418_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_297

@[reducible] noncomputable def ec24948_4418_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_285

@[reducible] noncomputable def ec24948_4418_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_272

@[reducible] noncomputable def ec24948_4418_1_384 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_339 g T)

@[reducible] noncomputable def ec24948_4418_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_349

@[reducible] noncomputable def ec24948_4418_1_387 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_339 g T)

@[reducible] noncomputable def ec24948_4418_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_355

@[reducible] noncomputable def ec24948_4418_1_401 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_370

@[reducible] noncomputable def ec24948_4418_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_353

@[reducible] noncomputable def ec24948_4418_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_402

@[reducible] noncomputable def ec24948_4418_1_423 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_145 ec24948_4418_1_168 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_4418_1_425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_401

@[reducible] noncomputable def ec24948_4418_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_385

@[reducible] noncomputable def ec24948_4418_1_431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_394

@[reducible] noncomputable def ec24948_4418_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_4418_1_0) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_96 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_275

@[reducible] noncomputable def ec24948_4418_1_433 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec24948_4418_1_339 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec24948_4418_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_431

@[reducible] noncomputable def ec24948_4418_1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_422

@[reducible] noncomputable def ec24948_4418_1_440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_423 g)

@[reducible] noncomputable def ec24948_4418_1_445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_429

@[reducible] noncomputable def ec24948_4418_1_446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_4418_1_160 (ec24948_4418_1_326 g a)

@[reducible] noncomputable def ec24948_4418_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_425

@[reducible] noncomputable def ec24948_4418_1_455 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_4418_1_40) :=
  ec24948_4418_1_89 ec24948_4418_1_76 ec24948_4418_1_311

@[reducible] noncomputable def ec24948_4418_1_456 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_4418_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec24948_4418_1_36 ec24948_4418_1_77 ec24948_4418_1_310

@[reducible] noncomputable def ec24948_4418_1_457 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec24948_4418_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec24948_4418_1_49 ec24948_4418_1_74 ec24948_4418_1_306

@[reducible] noncomputable def ec24948_4418_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_4418_1_12) :=
  ec24948_4418_1_110 ec24948_4418_1_77 ec24948_4418_1_265

@[reducible] noncomputable def ec24948_4418_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) ec24948_4418_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) ec24948_4418_1_48 ec24948_4418_1_63 ec24948_4418_1_286

@[reducible] noncomputable def ec24948_4418_1_460 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_24 (ec24948_4418_1_423 g)

@[reducible] noncomputable def ec24948_4418_1_462 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_160 (ec24948_4418_1_339 g T)

@[reducible] noncomputable def ec24948_4418_1_464 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_4418_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_110 (ec24948_4418_1_70 g) ec24948_4418_1_265

@[reducible] noncomputable def ec24948_4418_1_466 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) (ec24948_4418_1_440 g)

@[reducible] noncomputable def ec24948_4418_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_445

@[reducible] noncomputable def ec24948_4418_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_437

@[reducible] noncomputable def ec24948_4418_1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_436

@[reducible] noncomputable def ec24948_4418_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_449

@[reducible] noncomputable def ec24948_4418_1_476 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_460 g)

@[reducible] noncomputable def ec24948_4418_1_478 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec24948_4418_1_423 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec24948_4418_1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_472

@[reducible] noncomputable def ec24948_4418_1_483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_470

@[reducible] noncomputable def ec24948_4418_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_469

@[reducible] noncomputable def ec24948_4418_1_488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_471

@[reducible] noncomputable def ec24948_4418_1_489 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) (ec24948_4418_1_476 g)

@[reducible] noncomputable def ec24948_4418_1_490 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_14 ec24948_4418_1_164 ec24948_4418_1_303

@[reducible] noncomputable def ec24948_4418_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_483

@[reducible] noncomputable def ec24948_4418_1_500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_157 (ec24948_4418_1_432 g)

@[reducible] noncomputable def ec24948_4418_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_481

@[reducible] noncomputable def ec24948_4418_1_510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_488

@[reducible] noncomputable def ec24948_4418_1_513 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_485

@[reducible] noncomputable def ec24948_4418_1_517 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_508

@[reducible] noncomputable def ec24948_4418_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_491

@[reducible] noncomputable def ec24948_4418_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_513

@[reducible] noncomputable def ec24948_4418_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_510

@[reducible] noncomputable def ec24948_4418_1_534 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_517

@[reducible] noncomputable def ec24948_4418_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_525

@[reducible] noncomputable def ec24948_4418_1_536 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_4418_1_50) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec24948_4418_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_478 g)

@[reducible] noncomputable def ec24948_4418_1_537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_518

@[reducible] noncomputable def ec24948_4418_1_539 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_524

@[reducible] noncomputable def ec24948_4418_1_550 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_145 ec24948_4418_1_479 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec24948_4418_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_534

@[reducible] noncomputable def ec24948_4418_1_553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_145 ec24948_4418_1_477 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec24948_4418_1_555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec24948_4418_1_98) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec24948_4418_1_98 ec24948_4418_1_68 ec24948_4418_1_457

@[reducible] noncomputable def ec24948_4418_1_556 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_4418_1_84) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec24948_4418_1_84 ec24948_4418_1_74 ec24948_4418_1_456

@[reducible] noncomputable def ec24948_4418_1_560 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_535

@[reducible] noncomputable def ec24948_4418_1_562 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) ec24948_4418_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) ec24948_4418_1_94 ec24948_4418_1_76 ec24948_4418_1_459

@[reducible] noncomputable def ec24948_4418_1_563 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_539

@[reducible] noncomputable def ec24948_4418_1_564 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_4418_1_99) :=
  ec24948_4418_1_144 ec24948_4418_1_75 ec24948_4418_1_455

@[reducible] noncomputable def ec24948_4418_1_567 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec24948_4418_1_550 g)

@[reducible] noncomputable def ec24948_4418_1_569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec24948_4418_1_553 g)

@[reducible] noncomputable def ec24948_4418_1_571 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_215 ec24948_4418_1_121 (ec24948_4418_1_423 g)

@[reducible] noncomputable def ec24948_4418_1_580 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_145 ec24948_4418_1_121 (ec24948_4418_1_460 g)

@[reducible] noncomputable def ec24948_4418_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_560

@[reducible] noncomputable def ec24948_4418_1_584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_551

@[reducible] noncomputable def ec24948_4418_1_586 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_563

@[reducible] noncomputable def ec24948_4418_1_594 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_567 g)

@[reducible] noncomputable def ec24948_4418_1_596 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_569 g)

@[reducible] noncomputable def ec24948_4418_1_600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_582

@[reducible] noncomputable def ec24948_4418_1_601 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_4418_1_35) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) ec24948_4418_1_35 (ec24948_4418_1_440 g) ec24948_4418_1_295

@[reducible] noncomputable def ec24948_4418_1_602 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_580 g)

@[reducible] noncomputable def ec24948_4418_1_605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_586

@[reducible] noncomputable def ec24948_4418_1_607 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_584

@[reducible] noncomputable def ec24948_4418_1_616 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g)

@[reducible] noncomputable def ec24948_4418_1_621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_600

@[reducible] noncomputable def ec24948_4418_1_622 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec24948_4418_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec24948_4418_1_26 ec24948_4418_1_467 ec24948_4418_1_314

@[reducible] noncomputable def ec24948_4418_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_4418_1_40) :=
  ec24948_4418_1_89 ec24948_4418_1_467 ec24948_4418_1_311

@[reducible] noncomputable def ec24948_4418_1_626 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec24948_4418_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec24948_4418_1_56 ec24948_4418_1_467 ec24948_4418_1_270

@[reducible] noncomputable def ec24948_4418_1_628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_607

@[reducible] noncomputable def ec24948_4418_1_629 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) (ec24948_4418_1_602 g)

@[reducible] noncomputable def ec24948_4418_1_633 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_17 ec24948_4418_1_467 ec24948_4418_1_305

@[reducible] noncomputable def ec24948_4418_1_634 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_4418_1_43) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) ec24948_4418_1_43 (ec24948_4418_1_476 g) ec24948_4418_1_301

@[reducible] noncomputable def ec24948_4418_1_642 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_384 g T) ec24948_4418_1_486

@[reducible] noncomputable def ec24948_4418_1_644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_628

@[reducible] noncomputable def ec24948_4418_1_645 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_594 g) (ec24948_4418_1_72 g)

@[reducible] noncomputable def ec24948_4418_1_648 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_621

@[reducible] noncomputable def ec24948_4418_1_653 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562

@[reducible] noncomputable def ec24948_4418_1_657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec24948_4418_1_148 ec24948_4418_1_555

@[reducible] noncomputable def ec24948_4418_1_666 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec24948_4418_1_214 ec24948_4418_1_564

@[reducible] noncomputable def ec24948_4418_1_671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_644

@[reducible] noncomputable def ec24948_4418_1_672 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_145 (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec24948_4418_1_674 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_596 g) (ec24948_4418_1_116 T)

@[reducible] noncomputable def ec24948_4418_1_682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_648

@[reducible] noncomputable def ec24948_4418_1_685 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_672 g)

@[reducible] noncomputable def ec24948_4418_1_688 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec24948_4418_1_672 g)

@[reducible] noncomputable def ec24948_4418_1_692 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_672 g)

@[reducible] noncomputable def ec24948_4418_1_697 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_145 (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)

@[reducible] noncomputable def ec24948_4418_1_700 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_682

@[reducible] noncomputable def ec24948_4418_1_705 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626

@[reducible] noncomputable def ec24948_4418_1_706 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_4418_1_155) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec24948_4418_1_155 ec24948_4418_1_76 ec24948_4418_1_556

@[reducible] noncomputable def ec24948_4418_1_717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_4418_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_4418_1_93) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec24948_4418_1_93 ec24948_4418_1_637

@[reducible] noncomputable def ec24948_4418_1_718 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_697 g T)

@[reducible] noncomputable def ec24948_4418_1_721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_700

@[reducible] noncomputable def ec24948_4418_1_723 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_145 ec24948_4418_1_609 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec24948_4418_1_725 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec24948_4418_1_723 g)

@[reducible] noncomputable def ec24948_4418_1_727 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_4418_1_85) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) ec24948_4418_1_85 (ec24948_4418_1_70 g) (ec24948_4418_1_601 g)

@[reducible] noncomputable def ec24948_4418_1_736 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_23) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_23 (ec24948_4418_1_553 g) ec24948_4418_1_317

@[reducible] noncomputable def ec24948_4418_1_739 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_721

@[reducible] noncomputable def ec24948_4418_1_741 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_100) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_100 (ec24948_4418_1_20 g a) ec24948_4418_1_633

@[reducible] noncomputable def ec24948_4418_1_746 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_4418_1_99) :=
  ec24948_4418_1_144 ec24948_4418_1_76 ec24948_4418_1_625

@[reducible] noncomputable def ec24948_4418_1_747 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_725 g)

@[reducible] noncomputable def ec24948_4418_1_748 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec24948_4418_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec24948_4418_1_104 ec24948_4418_1_68 ec24948_4418_1_622

@[reducible] noncomputable def ec24948_4418_1_752 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_685 g ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_760 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_739

@[reducible] noncomputable def ec24948_4418_1_764 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_718 g T) (ec24948_4418_1_72 g)

@[reducible] noncomputable def ec24948_4418_1_766 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_760

@[reducible] noncomputable def ec24948_4418_1_772 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_4418_1_0) :=
  ec24948_4418_1_96 ec24948_4418_1_610 ec24948_4418_1_275

@[reducible] noncomputable def ec24948_4418_1_773 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_145 (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec24948_4418_1_775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_766

@[reducible] noncomputable def ec24948_4418_1_781 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_62 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_4418_1_688 g)

@[reducible] noncomputable def ec24948_4418_1_783 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Real.exp (ec24948_4418_1_773 g T)

@[reducible] noncomputable def ec24948_4418_1_786 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_160 (ec24948_4418_1_672 g) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_787 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_773 g T)

@[reducible] noncomputable def ec24948_4418_1_793 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec24948_4418_1_786 g)

@[reducible] noncomputable def ec24948_4418_1_797 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec24948_4418_1_237 ec24948_4418_1_706

@[reducible] noncomputable def ec24948_4418_1_800 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_775

@[reducible] noncomputable def ec24948_4418_1_806 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_786 g)

@[reducible] noncomputable def ec24948_4418_1_808 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_145 (ec24948_4418_1_688 g) ec24948_4418_1_158

@[reducible] noncomputable def ec24948_4418_1_811 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec24948_4418_1_137 ec24948_4418_1_748

@[reducible] noncomputable def ec24948_4418_1_820 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec24948_4418_1_214 ec24948_4418_1_746

@[reducible] noncomputable def ec24948_4418_1_823 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_16 (ec24948_4418_1_672 g) ec24948_4418_1_300

@[reducible] noncomputable def ec24948_4418_1_824 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec24948_4418_1_27) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec24948_4418_1_27 (ec24948_4418_1_672 g) ec24948_4418_1_288

@[reducible] noncomputable def ec24948_4418_1_831 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_140) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_140 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_741 g a)

@[reducible] noncomputable def ec24948_4418_1_843 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec24948_4418_1_157 ec24948_4418_1_772

@[reducible] noncomputable def ec24948_4418_1_846 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_4418_1_141) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) ec24948_4418_1_141 ec24948_4418_1_63 (ec24948_4418_1_727 g)

@[reducible] noncomputable def ec24948_4418_1_854 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_215 (ec24948_4418_1_571 g) ec24948_4418_1_435

@[reducible] noncomputable def ec24948_4418_1_855 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_781 g ec24948_4418_1_158

@[reducible] noncomputable def ec24948_4418_1_863 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_145 (ec24948_4418_1_571 g) ec24948_4418_1_475

@[reducible] noncomputable def ec24948_4418_1_869 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_79) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_79 (ec24948_4418_1_553 g) ec24948_4418_1_490

@[reducible] noncomputable def ec24948_4418_1_870 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 34359738368) (ec24948_4418_1_863 g)

@[reducible] noncomputable def ec24948_4418_1_877 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_863 g)

@[reducible] noncomputable def ec24948_4418_1_878 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_4418_1_78) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_161 (ec24948_4418_1_440 g) (ec24948_4418_1_634 g)

@[reducible] noncomputable def ec24948_4418_1_883 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_4418_1_93) :=
  ec24948_4418_1_717 ec24948_4418_1_458

@[reducible] noncomputable def ec24948_4418_1_885 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) (ec24948_4418_1_877 g)

@[reducible] noncomputable def ec24948_4418_1_888 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_4418_1_93) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_717 (ec24948_4418_1_464 g)

@[reducible] noncomputable def ec24948_4418_1_889 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_90) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_90 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_823 g)

@[reducible] noncomputable def ec24948_4418_1_898 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) (nat_lit 1) (ec24948_4418_1_877 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15866920))

@[reducible] noncomputable def ec24948_4418_1_899 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) (nat_lit 1) (ec24948_4418_1_877 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71629200))

@[reducible] noncomputable def ec24948_4418_1_908 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g)

@[reducible] noncomputable def ec24948_4418_1_923 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_781 g ec24948_4418_1_439

@[reducible] noncomputable def ec24948_4418_1_924 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_142) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_869 g)

@[reducible] noncomputable def ec24948_4418_1_934 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_244 (ec24948_4418_1_878 g)

@[reducible] noncomputable def ec24948_4418_1_946 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec24948_4418_1_199 ec24948_4418_1_883

@[reducible] noncomputable def ec24948_4418_1_949 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_199 (ec24948_4418_1_888 g)

@[reducible] noncomputable def ec24948_4418_1_950 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_108 ec24948_4418_1_467 (ec24948_4418_1_736 g)

@[reducible] noncomputable def ec24948_4418_1_968 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_4418_1_3) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) ec24948_4418_1_3 ec24948_4418_1_121 (ec24948_4418_1_899 g)

@[reducible] noncomputable def ec24948_4418_1_971 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_4418_1_446 g a (ec24948_4418_1_854 g)

@[reducible] noncomputable def ec24948_4418_1_974 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_4418_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) ec24948_4418_1_13 ec24948_4418_1_121 (ec24948_4418_1_898 g)

@[reducible] noncomputable def ec24948_4418_1_975 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_4418_1_78) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_161 (ec24948_4418_1_602 g) (ec24948_4418_1_634 g)

@[reducible] noncomputable def ec24948_4418_1_978 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_971 g a)

@[reducible] noncomputable def ec24948_4418_1_985 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_354 (ec24948_4418_1_408 (ec24948_4418_1_688 g) ec24948_4418_1_325)

@[reducible] noncomputable def ec24948_4418_1_992 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_149) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_149 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_950 g)

@[reducible] noncomputable def ec24948_4418_1_996 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_877 g) ec24948_4418_1_482

@[reducible] noncomputable def ec24948_4418_1_1000 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_4418_1_145 (ec24948_4418_1_971 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_4418_1_1013 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_244 (ec24948_4418_1_975 g)

@[reducible] noncomputable def ec24948_4418_1_1014 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_1000 g a)

@[reducible] noncomputable def ec24948_4418_1_1022 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_160 (ec24948_4418_1_688 g) (ec24948_4418_1_688 g)

@[reducible] noncomputable def ec24948_4418_1_1027 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_985 g ec24948_4418_1_249

@[reducible] noncomputable def ec24948_4418_1_1029 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_4418_1_95) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) ec24948_4418_1_95 ec24948_4418_1_164 (ec24948_4418_1_974 g)

@[reducible] noncomputable def ec24948_4418_1_1032 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_985 g ec24948_4418_1_329

@[reducible] noncomputable def ec24948_4418_1_1034 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_985 g ec24948_4418_1_328

@[reducible] noncomputable def ec24948_4418_1_1048 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_145 (ec24948_4418_1_1000 g a) (ec24948_4418_1_60 T)

@[reducible] noncomputable def ec24948_4418_1_1056 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_1048 g T a)

@[reducible] noncomputable def ec24948_4418_1_1073 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_198) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_198 ec24948_4418_1_610 (ec24948_4418_1_831 g a)

@[reducible] noncomputable def ec24948_4418_1_1080 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_344 (ec24948_4418_1_1032 g)

@[reducible] noncomputable def ec24948_4418_1_1096 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_138) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_138 ec24948_4418_1_610 (ec24948_4418_1_889 g)

@[reducible] noncomputable def ec24948_4418_1_1105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec24948_4418_1_91) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec24948_4418_1_91 (ec24948_4418_1_786 g) (ec24948_4418_1_824 g)

@[reducible] noncomputable def ec24948_4418_1_1107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_224) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_224 ec24948_4418_1_610 (ec24948_4418_1_924 g)

@[reducible] noncomputable def ec24948_4418_1_1108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_285) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_285 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1073 g a)

@[reducible] noncomputable def ec24948_4418_1_1109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1080 g ec24948_4418_1_323

@[reducible] noncomputable def ec24948_4418_1_1110 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_344 (ec24948_4418_1_1034 g) ec24948_4418_1_323

@[reducible] noncomputable def ec24948_4418_1_1112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_4418_1_92) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) ec24948_4418_1_92 (ec24948_4418_1_602 g) (ec24948_4418_1_968 g)

@[reducible] noncomputable def ec24948_4418_1_1119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_223) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_223 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1096 g)

@[reducible] noncomputable def ec24948_4418_1_1120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_4418_1_135) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) ec24948_4418_1_135 ec24948_4418_1_467 (ec24948_4418_1_1029 g)

@[reducible] noncomputable def ec24948_4418_1_1127 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)

@[reducible] noncomputable def ec24948_4418_1_1150 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_228) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_228 ec24948_4418_1_610 (ec24948_4418_1_992 g)

@[reducible] noncomputable def ec24948_4418_1_1152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_4418_1_133) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) ec24948_4418_1_133 ec24948_4418_1_75 (ec24948_4418_1_1112 g)

@[reducible] noncomputable def ec24948_4418_1_1154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g)

@[reducible] noncomputable def ec24948_4418_1_1156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_272) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_272 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1107 g)

@[reducible] noncomputable def ec24948_4418_1_1167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_355) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_355 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1108 g a)

@[reducible] noncomputable def ec24948_4418_1_1173 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_985 g ec24948_4418_1_834

@[reducible] noncomputable def ec24948_4418_1_1176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_985 g ec24948_4418_1_856

@[reducible] noncomputable def ec24948_4418_1_1184 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g)

@[reducible] noncomputable def ec24948_4418_1_1193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_284) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_284 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1150 g)

@[reducible] noncomputable def ec24948_4418_1_1196 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_462 g T (ec24948_4418_1_145 (ec24948_4418_1_145 (ec24948_4418_1_145 (ec24948_4418_1_446 g a (ec24948_4418_1_215 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_4418_1_435)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec24948_4418_1_60 T)) (ec24948_4418_1_786 g))

@[reducible] noncomputable def ec24948_4418_1_1197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ Real.exp (ec24948_4418_1_1196 g T a)

@[reducible] noncomputable def ec24948_4418_1_1198 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_370) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_370 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1156 g)

@[reducible] noncomputable def ec24948_4418_1_1203 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_394) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_394 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1167 g a)

@[reducible] noncomputable def ec24948_4418_1_1206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_160 (ec24948_4418_1_1022 g) (ec24948_4418_1_855 g)

@[reducible] noncomputable def ec24948_4418_1_1207 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_145 (ec24948_4418_1_1048 g T a) (ec24948_4418_1_786 g)

@[reducible] noncomputable def ec24948_4418_1_1212 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_1207 g T a)

@[reducible] noncomputable def ec24948_4418_1_1216 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_349) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_349 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1193 g)

@[reducible] noncomputable def ec24948_4418_1_1221 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_344 (ec24948_4418_1_1173 g) ec24948_4418_1_323

@[reducible] noncomputable def ec24948_4418_1_1228 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_344 (ec24948_4418_1_1176 g) ec24948_4418_1_323

@[reducible] noncomputable def ec24948_4418_1_1237 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_339 g T) (ec24948_4418_1_1207 g T a)

@[reducible] noncomputable def ec24948_4418_1_1245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_462 g T (ec24948_4418_1_1207 g T a)

@[reducible] noncomputable def ec24948_4418_1_1246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_297) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_297 (ec24948_4418_1_692 g) (ec24948_4418_1_1119 g)

@[reducible] noncomputable def ec24948_4418_1_1247 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_1245 g T a)

@[reducible] noncomputable def ec24948_4418_1_1251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec24948_4418_1_42) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec24948_4418_1_42 (ec24948_4418_1_1207 g T a) (ec24948_4418_1_433 g T)

@[reducible] noncomputable def ec24948_4418_1_1252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_385) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_385 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1216 g)

@[reducible] noncomputable def ec24948_4418_1_1261 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_353) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_353 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1246 g)

@[reducible] noncomputable def ec24948_4418_1_1276 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_402) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_402 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1261 g)

@[reducible] noncomputable def ec24948_4418_1_1295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec24948_4418_1_88) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec24948_4418_1_88 (ec24948_4418_1_773 g T) (ec24948_4418_1_1251 g T a)

@[reducible] noncomputable def ec24948_4418_1_1298 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_429) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_429 (ec24948_4418_1_747 g) (ec24948_4418_1_1252 g)

@[reducible] noncomputable def ec24948_4418_1_1314 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_422) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_422 (ec24948_4418_1_594 g) (ec24948_4418_1_1276 g)

@[reducible] noncomputable def ec24948_4418_1_1315 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_344 (ec24948_4418_1_1027 g) (ec24948_4418_1_1221 g)

@[reducible] noncomputable def ec24948_4418_1_1318 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1080 g (ec24948_4418_1_1228 g)

@[reducible] noncomputable def ec24948_4418_1_1332 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_445) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_445 (ec24948_4418_1_723 g) (ec24948_4418_1_1298 g)

@[reducible] noncomputable def ec24948_4418_1_1333 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_437) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_437 (ec24948_4418_1_550 g) (ec24948_4418_1_1314 g)

@[reducible] noncomputable def ec24948_4418_1_1339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_401) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_401 (ec24948_4418_1_1247 g T a) (ec24948_4418_1_1198 g)

@[reducible] noncomputable def ec24948_4418_1_1340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_431) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_431 (ec24948_4418_1_1247 g T a) (ec24948_4418_1_1203 g a)

@[reducible] noncomputable def ec24948_4418_1_1345 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_425) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_425 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1339 g T a)

@[reducible] noncomputable def ec24948_4418_1_1352 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_470) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_470 (ec24948_4418_1_747 g) (ec24948_4418_1_1333 g)

@[reducible] noncomputable def ec24948_4418_1_1354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_469) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_469 (ec24948_4418_1_787 g T) (ec24948_4418_1_1332 g)

@[reducible] noncomputable def ec24948_4418_1_1360 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec24948_4418_1_150) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec24948_4418_1_150 (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1295 g T a)

@[reducible] noncomputable def ec24948_4418_1_1361 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_436) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_436 (ec24948_4418_1_787 g T) (ec24948_4418_1_1340 g T a)

@[reducible] noncomputable def ec24948_4418_1_1366 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)

@[reducible] noncomputable def ec24948_4418_1_1373 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_449) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_449 (ec24948_4418_1_773 g T) (ec24948_4418_1_1345 g T a)

@[reducible] noncomputable def ec24948_4418_1_1376 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_483) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_483 (ec24948_4418_1_723 g) (ec24948_4418_1_1352 g)

@[reducible] noncomputable def ec24948_4418_1_1377 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_485) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_485 (ec24948_4418_1_718 g T) (ec24948_4418_1_1354 g T)

@[reducible] noncomputable def ec24948_4418_1_1380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_491) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_491 (ec24948_4418_1_72 g) (ec24948_4418_1_1376 g)

@[reducible] noncomputable def ec24948_4418_1_1382 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_513) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_513 (ec24948_4418_1_72 g) (ec24948_4418_1_1377 g T)

@[reducible] noncomputable def ec24948_4418_1_1383 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_471) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_471 (ec24948_4418_1_718 g T) (ec24948_4418_1_1361 g T a)

@[reducible] noncomputable def ec24948_4418_1_1387 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_488) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_488 (ec24948_4418_1_72 g) (ec24948_4418_1_1383 g T a)

@[reducible] noncomputable def ec24948_4418_1_1389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_524) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_524 (ec24948_4418_1_596 g) (ec24948_4418_1_1382 g T)

@[reducible] noncomputable def ec24948_4418_1_1392 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) ec24948_4418_1_518) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) ec24948_4418_1_518 (ec24948_4418_1_786 g) (ec24948_4418_1_1380 g)

@[reducible] noncomputable def ec24948_4418_1_1393 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_510) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_510 (ec24948_4418_1_596 g) (ec24948_4418_1_1387 g T a)

@[reducible] noncomputable def ec24948_4418_1_1394 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_539) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_539 (ec24948_4418_1_116 T) (ec24948_4418_1_1389 g T)

@[reducible] noncomputable def ec24948_4418_1_1398 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)

@[reducible] noncomputable def ec24948_4418_1_1408 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_525) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_525 (ec24948_4418_1_116 T) (ec24948_4418_1_1393 g T a)

@[reducible] noncomputable def ec24948_4418_1_1409 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_563) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_563 (ec24948_4418_1_384 g T) (ec24948_4418_1_1394 g T)

@[reducible] noncomputable def ec24948_4418_1_1410 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_472) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_472 (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1373 g T a)

@[reducible] noncomputable def ec24948_4418_1_1413 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6533939202269007769300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6533939202269007769300) ec24948_4418_1_586) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6533939202269007769300) ec24948_4418_1_586 (ec24948_4418_1_73 g) (ec24948_4418_1_1409 g T)

@[reducible] noncomputable def ec24948_4418_1_1419 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6533939202269007769300) ec24948_4418_1_605 (ec24948_4418_1_1413 g T)

@[reducible] noncomputable def ec24948_4418_1_1433 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_481) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_481 (ec24948_4418_1_747 g) (ec24948_4418_1_1410 g T a)

@[reducible] noncomputable def ec24948_4418_1_1440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_508) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_508 (ec24948_4418_1_723 g) (ec24948_4418_1_1433 g T a)

@[reducible] noncomputable def ec24948_4418_1_1442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_535) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_535 (ec24948_4418_1_1212 g T a) (ec24948_4418_1_1408 g T a)

@[reducible] noncomputable def ec24948_4418_1_1446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_517) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_517 (ec24948_4418_1_787 g T) (ec24948_4418_1_1440 g T a)

@[reducible] noncomputable def ec24948_4418_1_1449 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_560) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_560 (ec24948_4418_1_1056 g T a) (ec24948_4418_1_1442 g T a)

@[reducible] noncomputable def ec24948_4418_1_1450 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_534) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_534 (ec24948_4418_1_718 g T) (ec24948_4418_1_1446 g T a)

@[reducible] noncomputable def ec24948_4418_1_1451 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_551) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_551 (ec24948_4418_1_72 g) (ec24948_4418_1_1450 g T a)

@[reducible] noncomputable def ec24948_4418_1_1454 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_584) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_584 (ec24948_4418_1_339 g T) (ec24948_4418_1_1451 g T a)

@[reducible] noncomputable def ec24948_4418_1_1455 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_582) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_582 (ec24948_4418_1_806 g) (ec24948_4418_1_1449 g T a)

@[reducible] noncomputable def ec24948_4418_1_1456 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_600) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_600 (ec24948_4418_1_553 g) (ec24948_4418_1_1455 g T a)

@[reducible] noncomputable def ec24948_4418_1_1459 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_607) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_607 (ec24948_4418_1_1207 g T a) (ec24948_4418_1_1454 g T a)

@[reducible] noncomputable def ec24948_4418_1_1460 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_621) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_621 (ec24948_4418_1_1014 g a) (ec24948_4418_1_1456 g T a)

@[reducible] noncomputable def ec24948_4418_1_1463 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_628) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_628 (ec24948_4418_1_596 g) (ec24948_4418_1_1459 g T a)

@[reducible] noncomputable def ec24948_4418_1_1466 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) ec24948_4418_1_644) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) ec24948_4418_1_644 (ec24948_4418_1_116 T) (ec24948_4418_1_1463 g T a)

@[reducible] noncomputable def ec24948_4418_1_1467 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_648) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_648 (ec24948_4418_1_971 g a) (ec24948_4418_1_1460 g T a)

@[reducible] noncomputable def ec24948_4418_1_1472 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)

@[reducible] noncomputable def ec24948_4418_1_1484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_682) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_682 (ec24948_4418_1_978 g a) (ec24948_4418_1_1467 g T a)

@[reducible] noncomputable def ec24948_4418_1_1485 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_700) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_700 (ec24948_4418_1_67 g) (ec24948_4418_1_1484 g T a)

@[reducible] noncomputable def ec24948_4418_1_1488 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_721) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_721 (ec24948_4418_1_692 g) (ec24948_4418_1_1485 g T a)

@[reducible] noncomputable def ec24948_4418_1_1492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_739) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_739 (ec24948_4418_1_594 g) (ec24948_4418_1_1488 g T a)

@[reducible] noncomputable def ec24948_4418_1_1494 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_760) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_760 (ec24948_4418_1_326 g a) (ec24948_4418_1_1492 g T a)

@[reducible] noncomputable def ec24948_4418_1_1496 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_766) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_766 (ec24948_4418_1_863 g) (ec24948_4418_1_1494 g T a)

@[reducible] noncomputable def ec24948_4418_1_1497 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) ec24948_4418_1_775) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) ec24948_4418_1_775 (ec24948_4418_1_550 g) (ec24948_4418_1_1496 g T a)

@[reducible] noncomputable def ec24948_4418_1_1500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)

@[reducible] noncomputable def ec24948_4418_1_1876 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_61 (ec24948_4418_1_57 (z i))

@[reducible] noncomputable def ec24948_4418_1_1877 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_160 (ec24948_4418_1_1876 g z i) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_1878 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_354 (ec24948_4418_1_408 (ec24948_4418_1_1876 g z i) ec24948_4418_1_325)

@[reducible] noncomputable def ec24948_4418_1_1879 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_1878 g z i ec24948_4418_1_260

@[reducible] noncomputable def ec24948_4418_1_1880 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_1878 g z i ec24948_4418_1_328

@[reducible] noncomputable def ec24948_4418_1_1881 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_160 (ec24948_4418_1_1877 g z i) (ec24948_4418_1_923 g)

@[reducible] noncomputable def ec24948_4418_1_1882 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_361 (ec24948_4418_1_1877 g z i) (ec24948_4418_1_1206 g)

@[reducible] noncomputable def ec24948_4418_1_1883 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_344 (ec24948_4418_1_1880 g z i)

@[reducible] noncomputable def ec24948_4418_1_1884 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_1883 g z i ec24948_4418_1_323

@[reducible] noncomputable def ec24948_4418_1_1886 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_1883 g z i (ec24948_4418_1_1109 g)

@[reducible] noncomputable def ec24948_4418_1_1887 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_1883 g z i (ec24948_4418_1_1318 g)

@[reducible] noncomputable def ec24948_4418_1_1888 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_501 (ec24948_4418_1_1884 g z i)

@[reducible] noncomputable def ec24948_4418_1_1889 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_344 (ec24948_4418_1_1879 g z i) (ec24948_4418_1_1315 g)

@[reducible] noncomputable def ec24948_4418_1_1890 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_361 (ec24948_4418_1_808 g) (ec24948_4418_1_1881 g z i)

@[reducible] noncomputable def ec24948_4418_1_1891 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_501 (ec24948_4418_1_1887 g z i)

@[reducible] noncomputable def ec24948_4418_1_1892 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec24948_4418_1_501 (ec24948_4418_1_1886 g z i)

@[reducible] noncomputable def ec24948_4418_1_2248 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_773 g T

@[reducible] noncomputable def ec24948_4418_1_2249 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_4418_1_971 g a

@[reducible] noncomputable def ec24948_4418_1_2250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_4418_1_1000 g a

@[reducible] noncomputable def ec24948_4418_1_2253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1245 g T a

@[reducible] noncomputable def ec24948_4418_1_2254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1048 g T a

@[reducible] noncomputable def ec24948_4418_1_2257 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1207 g T a

@[reducible] noncomputable def ec24948_5067_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19724) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2415872) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_38 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a

@[reducible] noncomputable def ec24948_5067_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_60 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_5067_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec24948_5067_1_34

@[reducible] noncomputable def ec24948_5067_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19724) ec24948_5067_1_0

@[reducible] noncomputable def ec24948_5067_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec24948_5067_1_14

@[reducible] noncomputable def ec24948_5067_1_69 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec24948_5067_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec24948_5067_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec24948_5067_1_28

@[reducible] noncomputable def ec24948_5067_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_5067_1_5

@[reducible] noncomputable def ec24948_5067_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec24948_5067_1_36

@[reducible] noncomputable def ec24948_5067_1_72 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5067_1_60 g)

@[reducible] noncomputable def ec24948_5067_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec24948_5067_1_17

@[reducible] noncomputable def ec24948_5067_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec24948_5067_1_47

@[reducible] noncomputable def ec24948_5067_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec24948_5067_1_3

@[reducible] noncomputable def ec24948_5067_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec24948_5067_1_22

@[reducible] noncomputable def ec24948_5067_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec24948_5067_1_8

@[reducible] noncomputable def ec24948_5067_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec24948_5067_1_28

@[reducible] noncomputable def ec24948_5067_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_5067_1_35

@[reducible] noncomputable def ec24948_5067_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2415872) ec24948_5067_1_2

@[reducible] noncomputable def ec24948_5067_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec24948_5067_1_60 g)

@[reducible] noncomputable def ec24948_5067_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec24948_5067_1_68

@[reducible] noncomputable def ec24948_5067_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec24948_5067_1_73

@[reducible] noncomputable def ec24948_5067_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2415872) ec24948_5067_1_84

@[reducible] noncomputable def ec24948_5067_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec24948_5067_1_64

@[reducible] noncomputable def ec24948_5067_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19724) ec24948_5067_1_65

@[reducible] noncomputable def ec24948_5067_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec24948_5067_1_77

@[reducible] noncomputable def ec24948_5067_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec24948_5067_1_82

@[reducible] noncomputable def ec24948_5067_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec24948_5067_1_76

@[reducible] noncomputable def ec24948_5067_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_5067_1_83

@[reducible] noncomputable def ec24948_5067_1_114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec24948_5067_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec24948_5067_1_80

@[reducible] noncomputable def ec24948_5067_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec24948_5067_1_79

@[reducible] noncomputable def ec24948_5067_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec24948_5067_1_117

@[reducible] noncomputable def ec24948_5067_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec24948_5067_1_110

@[reducible] noncomputable def ec24948_5067_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec24948_5067_1_103

@[reducible] noncomputable def ec24948_5067_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec24948_5067_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109

@[reducible] noncomputable def ec24948_5067_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec24948_5067_1_99

@[reducible] noncomputable def ec24948_5067_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_113 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_5067_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec24948_5067_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

@[reducible] noncomputable def ec24948_5067_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9524))

@[reducible] noncomputable def ec24948_5067_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9780))

@[reducible] noncomputable def ec24948_5067_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2415872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2415872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2415872) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2415872))

@[reducible] noncomputable def ec24948_5067_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec24948_5067_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

@[reducible] noncomputable def ec24948_5067_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

@[reducible] noncomputable def ec24948_5067_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec24948_5067_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19724) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19724))

@[reducible] noncomputable def ec24948_5067_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec24948_5067_1_237 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_113 (ec24948_5067_1_38 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)

@[reducible] noncomputable def ec24948_5067_1_244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_170 g (ec24948_5067_1_38 g a)

@[reducible] noncomputable def ec24948_5067_1_309 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_102 ec24948_5067_1_121 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_5067_1_312 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_102 ec24948_5067_1_140 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_5067_1_318 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_61 (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real ec24948_5067_1_45)) (ec24948_5067_1_63 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5067_1_329 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5067_1_312 g)

@[reducible] noncomputable def ec24948_5067_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec24948_5067_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec24948_5067_1_3 ec24948_5067_1_51 ec24948_5067_1_206

@[reducible] noncomputable def ec24948_5067_1_337 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec24948_5067_1_28) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_69 (ec24948_5067_1_60 g) ec24948_5067_1_189

@[reducible] noncomputable def ec24948_5067_1_338 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec24948_5067_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec24948_5067_1_47 ec24948_5067_1_58 ec24948_5067_1_211

@[reducible] noncomputable def ec24948_5067_1_339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec24948_5067_1_28) :=
  ec24948_5067_1_69 ec24948_5067_1_58 ec24948_5067_1_189

@[reducible] noncomputable def ec24948_5067_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_5067_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec24948_5067_1_35 ec24948_5067_1_57 ec24948_5067_1_219

@[reducible] noncomputable def ec24948_5067_1_341 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Inv.inv.{0} Real Real.instInv (ec24948_5067_1_312 g)

@[reducible] noncomputable def ec24948_5067_1_343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec24948_5067_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec24948_5067_1_17 ec24948_5067_1_62 ec24948_5067_1_191

@[reducible] noncomputable def ec24948_5067_1_346 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_113 (ec24948_5067_1_244 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)

@[reducible] noncomputable def ec24948_5067_1_347 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec24948_5067_1_329 g)

@[reducible] noncomputable def ec24948_5067_1_349 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5067_1_341 g)

@[reducible] noncomputable def ec24948_5067_1_353 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec24948_5067_1_349 g)

@[reducible] noncomputable def ec24948_5067_1_365 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_102 (ec24948_5067_1_309 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5067_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_102 ec24948_5067_1_328 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_5067_1_382 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_61 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_5067_1_318 g T)

@[reducible] noncomputable def ec24948_5067_1_390 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5067_1_381 g)

@[reducible] noncomputable def ec24948_5067_1_397 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec24948_5067_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec24948_5067_1_77 ec24948_5067_1_50 ec24948_5067_1_336

@[reducible] noncomputable def ec24948_5067_1_398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec24948_5067_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec24948_5067_1_73 ec24948_5067_1_50 ec24948_5067_1_343

@[reducible] noncomputable def ec24948_5067_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec24948_5067_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec24948_5067_1_76 ec24948_5067_1_51 ec24948_5067_1_338

@[reducible] noncomputable def ec24948_5067_1_400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_5067_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec24948_5067_1_83 ec24948_5067_1_56 ec24948_5067_1_340

@[reducible] noncomputable def ec24948_5067_1_403 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_102 (ec24948_5067_1_346 g a) (ec24948_5067_1_63 T)

@[reducible] noncomputable def ec24948_5067_1_405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec24948_5067_1_88 (ec24948_5067_1_312 g)

@[reducible] noncomputable def ec24948_5067_1_406 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec24948_5067_1_390 g)

@[reducible] noncomputable def ec24948_5067_1_408 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_102 ec24948_5067_1_88 (ec24948_5067_1_341 g)

@[reducible] noncomputable def ec24948_5067_1_416 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5067_1_408 g)

@[reducible] noncomputable def ec24948_5067_1_417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec24948_5067_1_22) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) ec24948_5067_1_22 (ec24948_5067_1_329 g) ec24948_5067_1_203

@[reducible] noncomputable def ec24948_5067_1_419 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) (nat_lit 1) (ec24948_5067_1_390 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1295104))

@[reducible] noncomputable def ec24948_5067_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec24948_5067_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec24948_5067_1_8 ec24948_5067_1_345 ec24948_5067_1_224

@[reducible] noncomputable def ec24948_5067_1_426 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_170 g (ec24948_5067_1_381 g)

@[reducible] noncomputable def ec24948_5067_1_427 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec24948_5067_1_416 g)

@[reducible] noncomputable def ec24948_5067_1_429 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec24948_5067_1_14) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) ec24948_5067_1_14 (ec24948_5067_1_349 g) ec24948_5067_1_193

@[reducible] noncomputable def ec24948_5067_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_425 T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec24948_5067_1_435 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400

@[reducible] noncomputable def ec24948_5067_1_438 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397

@[reducible] noncomputable def ec24948_5067_1_440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Real.exp (ec24948_5067_1_432 g T)

@[reducible] noncomputable def ec24948_5067_1_442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_382 g T (ec24948_5067_1_237 g a)

@[reducible] noncomputable def ec24948_5067_1_443 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec24948_5067_1_36) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec24948_5067_1_36 (ec24948_5067_1_381 g) (ec24948_5067_1_114 g)

@[reducible] noncomputable def ec24948_5067_1_452 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_102 (ec24948_5067_1_403 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5067_1_453 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ Real.exp (ec24948_5067_1_452 g T a)

@[reducible] noncomputable def ec24948_5067_1_454 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_256 (ec24948_5067_1_306 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240)

@[reducible] noncomputable def ec24948_5067_1_456 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_256 (ec24948_5067_1_306 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5067_1_240)

@[reducible] noncomputable def ec24948_5067_1_457 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_256 (ec24948_5067_1_306 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240)

@[reducible] noncomputable def ec24948_5067_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec24948_5067_1_99) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec24948_5067_1_99 ec24948_5067_1_56 ec24948_5067_1_398

@[reducible] noncomputable def ec24948_5067_1_459 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_256 (ec24948_5067_1_306 (ec24948_5067_1_38 g a) ec24948_5067_1_240)

@[reducible] noncomputable def ec24948_5067_1_460 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec24948_5067_1_110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec24948_5067_1_110 ec24948_5067_1_56 ec24948_5067_1_399

@[reducible] noncomputable def ec24948_5067_1_461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec24948_5067_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec24948_5067_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec24948_5067_1_82 ec24948_5067_1_428

@[reducible] noncomputable def ec24948_5067_1_464 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec24948_5067_1_79) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) ec24948_5067_1_79 (ec24948_5067_1_60 g) (ec24948_5067_1_417 g)

@[reducible] noncomputable def ec24948_5067_1_465 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19724) ec24948_5067_1_0) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19724) ec24948_5067_1_0 (ec24948_5067_1_390 g) ec24948_5067_1_222

@[reducible] noncomputable def ec24948_5067_1_466 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec24948_5067_1_34) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) ec24948_5067_1_34 ec24948_5067_1_88 (ec24948_5067_1_419 g)

@[reducible] noncomputable def ec24948_5067_1_468 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g)

@[reducible] noncomputable def ec24948_5067_1_473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec24948_5067_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec24948_5067_1_80 ec24948_5067_1_50 ec24948_5067_1_424

@[reducible] noncomputable def ec24948_5067_1_477 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2415872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2415872) ec24948_5067_1_2) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2415872) ec24948_5067_1_2 (ec24948_5067_1_416 g) ec24948_5067_1_204

@[reducible] noncomputable def ec24948_5067_1_480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_5067_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec24948_5067_1_5 ec24948_5067_1_423 ec24948_5067_1_205

@[reducible] noncomputable def ec24948_5067_1_481 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_457 g ec24948_5067_1_186

@[reducible] noncomputable def ec24948_5067_1_482 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_457 g ec24948_5067_1_180

@[reducible] noncomputable def ec24948_5067_1_484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_454 g ec24948_5067_1_235

@[reducible] noncomputable def ec24948_5067_1_486 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_454 g ec24948_5067_1_239

@[reducible] noncomputable def ec24948_5067_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458

@[reducible] noncomputable def ec24948_5067_1_491 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_457 g ec24948_5067_1_243

@[reducible] noncomputable def ec24948_5067_1_492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_454 g ec24948_5067_1_243

@[reducible] noncomputable def ec24948_5067_1_494 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_457 g ec24948_5067_1_245

@[reducible] noncomputable def ec24948_5067_1_495 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_454 g ec24948_5067_1_247

@[reducible] noncomputable def ec24948_5067_1_498 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_457 g ec24948_5067_1_235

@[reducible] noncomputable def ec24948_5067_1_499 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_457 g ec24948_5067_1_239

@[reducible] noncomputable def ec24948_5067_1_500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_456 g ec24948_5067_1_243

@[reducible] noncomputable def ec24948_5067_1_501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460

@[reducible] noncomputable def ec24948_5067_1_510 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_459 g a ec24948_5067_1_243

@[reducible] noncomputable def ec24948_5067_1_515 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec24948_5067_1_64) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) ec24948_5067_1_64 ec24948_5067_1_62 (ec24948_5067_1_466 g)

@[reducible] noncomputable def ec24948_5067_1_520 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473

@[reducible] noncomputable def ec24948_5067_1_526 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480

@[reducible] noncomputable def ec24948_5067_1_529 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec24948_5067_1_117) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) ec24948_5067_1_117 ec24948_5067_1_57 (ec24948_5067_1_464 g)

@[reducible] noncomputable def ec24948_5067_1_532 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_425 T (ec24948_5067_1_365 g)

@[reducible] noncomputable def ec24948_5067_1_533 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec24948_5067_1_68) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) ec24948_5067_1_68 (ec24948_5067_1_329 g) (ec24948_5067_1_429 g)

@[reducible] noncomputable def ec24948_5067_1_534 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_382 g T (ec24948_5067_1_426 g)

@[reducible] noncomputable def ec24948_5067_1_535 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec24948_5067_1_82) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_461 (ec24948_5067_1_337 g)

@[reducible] noncomputable def ec24948_5067_1_536 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec24948_5067_1_82) :=
  ec24948_5067_1_461 ec24948_5067_1_339

@[reducible] noncomputable def ec24948_5067_1_537 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_269 (ec24948_5067_1_492 g)

@[reducible] noncomputable def ec24948_5067_1_538 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_269 (ec24948_5067_1_510 g a)

@[reducible] noncomputable def ec24948_5067_1_539 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec24948_5067_1_103) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) ec24948_5067_1_103 (ec24948_5067_1_60 g) (ec24948_5067_1_515 g)

@[reducible] noncomputable def ec24948_5067_1_541 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g)

@[reducible] noncomputable def ec24948_5067_1_551 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g)

@[reducible] noncomputable def ec24948_5067_1_555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec24948_5067_1_156 ec24948_5067_1_536

@[reducible] noncomputable def ec24948_5067_1_563 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_156 (ec24948_5067_1_535 g)

@[reducible] noncomputable def ec24948_5067_1_571 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_269 (ec24948_5067_1_491 g) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_572 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_269 (ec24948_5067_1_500 g) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_573 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_537 g ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_574 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_269 (ec24948_5067_1_484 g) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_575 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_269 (ec24948_5067_1_486 g) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_576 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_269 (ec24948_5067_1_495 g) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_577 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2415872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2415872) ec24948_5067_1_84) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2415872) ec24948_5067_1_84 (ec24948_5067_1_349 g) (ec24948_5067_1_477 g)

@[reducible] noncomputable def ec24948_5067_1_578 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_538 g a ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_581 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g)

@[reducible] noncomputable def ec24948_5067_1_603 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19724) ec24948_5067_1_65) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19724) ec24948_5067_1_65 (ec24948_5067_1_416 g) (ec24948_5067_1_465 g)

@[reducible] noncomputable def ec24948_5067_1_604 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g)

@[reducible] noncomputable def ec24948_5067_1_615 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g)

@[reducible] noncomputable def ec24948_5067_1_618 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_463 T (ec24948_5067_1_481 g)

@[reducible] noncomputable def ec24948_5067_1_621 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_463 T (ec24948_5067_1_482 g)

@[reducible] noncomputable def ec24948_5067_1_622 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_454 g (ec24948_5067_1_498 g)

@[reducible] noncomputable def ec24948_5067_1_623 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_454 g (ec24948_5067_1_519 T)

@[reducible] noncomputable def ec24948_5067_1_624 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_456 g (ec24948_5067_1_519 T)

@[reducible] noncomputable def ec24948_5067_1_625 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_463 T (ec24948_5067_1_491 g)

@[reducible] noncomputable def ec24948_5067_1_626 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_463 T (ec24948_5067_1_494 g)

@[reducible] noncomputable def ec24948_5067_1_627 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_463 T (ec24948_5067_1_499 g)

@[reducible] noncomputable def ec24948_5067_1_628 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_459 g a (ec24948_5067_1_519 T)

@[reducible] noncomputable def ec24948_5067_1_636 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_623 g T)

@[reducible] noncomputable def ec24948_5067_1_637 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_269 (ec24948_5067_1_628 g T a)

@[reducible] noncomputable def ec24948_5067_1_639 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_257 (ec24948_5067_1_532 g T) (ec24948_5067_1_442 g T a)

@[reducible] noncomputable def ec24948_5067_1_640 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_257 (ec24948_5067_1_452 g T a) (ec24948_5067_1_534 g T)

@[reducible] noncomputable def ec24948_5067_1_642 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_269 (ec24948_5067_1_622 g) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_643 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_624 g T) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_636 g T ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_645 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_625 g T) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_637 g T a ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_654 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_456 g (ec24948_5067_1_621 g T)

@[reducible] noncomputable def ec24948_5067_1_655 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_454 g (ec24948_5067_1_618 g T)

@[reducible] noncomputable def ec24948_5067_1_656 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_459 g a (ec24948_5067_1_621 g T)

@[reducible] noncomputable def ec24948_5067_1_657 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_454 g (ec24948_5067_1_626 g T)

@[reducible] noncomputable def ec24948_5067_1_658 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_454 g (ec24948_5067_1_627 g T)

@[reducible] noncomputable def ec24948_5067_1_659 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_454 g (ec24948_5067_1_625 g T)

@[reducible] noncomputable def ec24948_5067_1_660 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_456 g (ec24948_5067_1_625 g T)

@[reducible] noncomputable def ec24948_5067_1_661 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_459 g a (ec24948_5067_1_625 g T)

@[reducible] noncomputable def ec24948_5067_1_663 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_537 g (ec24948_5067_1_578 g a)

@[reducible] noncomputable def ec24948_5067_1_664 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_538 g a (ec24948_5067_1_572 g)

@[reducible] noncomputable def ec24948_5067_1_667 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_657 g T)

@[reducible] noncomputable def ec24948_5067_1_668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_659 g T)

@[reducible] noncomputable def ec24948_5067_1_669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_269 (ec24948_5067_1_661 g T a)

@[reducible] noncomputable def ec24948_5067_1_671 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_654 g T) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_674 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_660 g T) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_676 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_667 g T ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_677 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_668 g T ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_678 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_658 g T) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_679 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_669 g T a ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_691 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_5067_1_537 g (ec24948_5067_1_664 g a)

@[reducible] noncomputable def ec24948_5067_1_695 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_637 g T a (ec24948_5067_1_643 g T)

@[reducible] noncomputable def ec24948_5067_1_707 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_269 (ec24948_5067_1_656 g T a) (ec24948_5067_1_671 g T)

@[reducible] noncomputable def ec24948_5067_1_709 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_669 g T a (ec24948_5067_1_674 g T)

@[reducible] noncomputable def ec24948_5067_1_714 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_636 g T (ec24948_5067_1_695 g T a)

@[reducible] noncomputable def ec24948_5067_1_721 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_668 g T (ec24948_5067_1_709 g T a)

@[reducible] noncomputable def ec24948_5067_1_722 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_667 g T (ec24948_5067_1_709 g T a)

@[reducible] noncomputable def ec24948_5651_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.zeta (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec24948_5651_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g Bool.false

@[reducible] noncomputable def ec24948_5651_1_52 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec24948_5651_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T

@[reducible] noncomputable def ec24948_5651_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_5651_1_76 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g)

@[reducible] noncomputable def ec24948_5651_1_79 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_94 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Bool → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g)

@[reducible] noncomputable def ec24948_5651_1_101 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @MvPolynomial.totalDegree.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring

@[reducible] noncomputable def ec24948_5651_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_5651_1_63

@[reducible] noncomputable def ec24948_5651_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_52 g)

@[reducible] noncomputable def ec24948_5651_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec24948_5651_1_41

@[reducible] noncomputable def ec24948_5651_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_18

@[reducible] noncomputable def ec24948_5651_1_129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_20 (ec24948_5651_1_58 g T)

@[reducible] noncomputable def ec24948_5651_1_134 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_103 g)

@[reducible] noncomputable def ec24948_5651_1_140 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_19 (ec24948_5651_1_52 g)

@[reducible] noncomputable def ec24948_5651_1_143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24948_5651_1_73 g)

@[reducible] noncomputable def ec24948_5651_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_120

@[reducible] noncomputable def ec24948_5651_1_152 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) Bool.false

@[reducible] noncomputable def ec24948_5651_1_165 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec24948_5651_1_129 g T)

@[reducible] noncomputable def ec24948_5651_1_168 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_140 g)

@[reducible] noncomputable def ec24948_5651_1_169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_129 g T)

@[reducible] noncomputable def ec24948_5651_1_176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g)

@[reducible] noncomputable def ec24948_5651_1_179 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_144

@[reducible] noncomputable def ec24948_5651_1_186 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_73 g) ec24948_5651_1_85

@[reducible] noncomputable def ec24948_5651_1_194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_149 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g)

@[reducible] noncomputable def ec24948_5651_1_206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_194 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)

@[reducible] noncomputable def ec24948_5651_1_207 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec24948_5651_1_129 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec24948_5651_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) (nat_lit 1) ec24948_5651_1_131 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47952))

@[reducible] noncomputable def ec24948_5651_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec24948_5651_1_131 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec24948_5651_1_215 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_176 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_180

@[reducible] noncomputable def ec24948_5651_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) (nat_lit 1) ec24948_5651_1_131 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48848))

@[reducible] noncomputable def ec24948_5651_1_248 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_215 g)

@[reducible] noncomputable def ec24948_5651_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_217

@[reducible] noncomputable def ec24948_5651_1_254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_220 T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_260 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_211 (ec24948_5651_1_58 g T)

@[reducible] noncomputable def ec24948_5651_1_262 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_26 g) (ec24948_5651_1_89 T)

@[reducible] noncomputable def ec24948_5651_1_269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 ec24948_5651_1_125 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_5651_1_273 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_179 g ec24948_5651_1_131

@[reducible] noncomputable def ec24948_5651_1_278 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_254 g T)

@[reducible] noncomputable def ec24948_5651_1_281 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_161 T (ec24948_5651_1_168 g)

@[reducible] noncomputable def ec24948_5651_1_283 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) ec24948_5651_1_110 (ec24948_5651_1_58 g T)

@[reducible] noncomputable def ec24948_5651_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_252

@[reducible] noncomputable def ec24948_5651_1_285 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_176 g ec24948_5651_1_131

@[reducible] noncomputable def ec24948_5651_1_297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_220 T (ec24948_5651_1_140 g)

@[reducible] noncomputable def ec24948_5651_1_306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 ec24948_5651_1_174 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_5651_1_308 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 (ec24948_5651_1_23 (ec24948_5651_1_84 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_5651_1_311 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_279 (ec24948_5651_1_52 g)

@[reducible] noncomputable def ec24948_5651_1_313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 (ec24948_5651_1_215 g)

@[reducible] noncomputable def ec24948_5651_1_317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_237 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5651_1_98

@[reducible] noncomputable def ec24948_5651_1_324 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_250 (ec24948_5651_1_140 g)

@[reducible] noncomputable def ec24948_5651_1_330 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec24948_5651_1_47) ec24948_5651_1_67) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec24948_5651_1_47) ec24948_5651_1_67 (@Finsupp.instAddZeroClass.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))

@[reducible] noncomputable def ec24948_5651_1_333 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_297 g T)

@[reducible] noncomputable def ec24948_5651_1_334 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_306 g)

@[reducible] noncomputable def ec24948_5651_1_342 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_237 (ec24948_5651_1_52 g) ec24948_5651_1_110

@[reducible] noncomputable def ec24948_5651_1_344 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_149 (ec24948_5651_1_206 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)

@[reducible] noncomputable def ec24948_5651_1_345 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_19 (ec24948_5651_1_308 g)

@[reducible] noncomputable def ec24948_5651_1_346 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_254 g T)

@[reducible] noncomputable def ec24948_5651_1_353 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_317 g)

@[reducible] noncomputable def ec24948_5651_1_361 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_345 g)

@[reducible] noncomputable def ec24948_5651_1_363 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec24948_5651_1_306 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec24948_5651_1_365 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_342 g)

@[reducible] noncomputable def ec24948_5651_1_366 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_346 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g)

@[reducible] noncomputable def ec24948_5651_1_367 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_262 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec24948_5651_1_372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) T (ec24948_5651_1_283 g T)

@[reducible] noncomputable def ec24948_5651_1_377 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_19 (ec24948_5651_1_342 g)

@[reducible] noncomputable def ec24948_5651_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_176 g (ec24948_5651_1_273 g)

@[reducible] noncomputable def ec24948_5651_1_382 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_334 g) (ec24948_5651_1_79 g)

@[reducible] noncomputable def ec24948_5651_1_383 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_313 g (ec24948_5651_1_129 g T)

@[reducible] noncomputable def ec24948_5651_1_390 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_377 g)

@[reducible] noncomputable def ec24948_5651_1_404 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_220 T (ec24948_5651_1_273 g)

@[reducible] noncomputable def ec24948_5651_1_405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec24948_5651_1_383 g T)

@[reducible] noncomputable def ec24948_5651_1_407 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_383 g T)

@[reducible] noncomputable def ec24948_5651_1_408 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 ec24948_5651_1_319 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)

@[reducible] noncomputable def ec24948_5651_1_418 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_406 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)

@[reducible] noncomputable def ec24948_5651_1_420 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_408 g)

@[reducible] noncomputable def ec24948_5651_1_423 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) (ec24948_5651_1_383 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

@[reducible] noncomputable def ec24948_5651_1_425 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_5651_1_63) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec24948_5651_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_5651_1_363 g)

@[reducible] noncomputable def ec24948_5651_1_430 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) (nat_lit 1) (ec24948_5651_1_383 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192))

@[reducible] noncomputable def ec24948_5651_1_433 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_311 g) (ec24948_5651_1_89 T)

@[reducible] noncomputable def ec24948_5651_1_436 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_433 g T)

@[reducible] noncomputable def ec24948_5651_1_438 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_344 g) (ec24948_5651_1_89 T)

@[reducible] noncomputable def ec24948_5651_1_439 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OfNat.ofNat.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (nat_lit 1) (@One.toOfNat1.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@AddMonoidAlgebra.zero.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec24948_5651_1_47) ec24948_5651_1_67 (@Finsupp.instZero.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec24948_5651_1_47)))

@[reducible] noncomputable def ec24948_5651_1_441 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_279 (ec24948_5651_1_308 g)

@[reducible] noncomputable def ec24948_5651_1_442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 ec24948_5651_1_337 (ec24948_5651_1_129 g T)

@[reducible] noncomputable def ec24948_5651_1_443 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_145 (ec24948_5651_1_324 g) ec24948_5651_1_131

@[reducible] noncomputable def ec24948_5651_1_446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_250 (ec24948_5651_1_345 g)

@[reducible] noncomputable def ec24948_5651_1_447 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_20 (ec24948_5651_1_372 g T))

@[reducible] noncomputable def ec24948_5651_1_456 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_279 (ec24948_5651_1_342 g)

@[reducible] noncomputable def ec24948_5651_1_457 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_250 (ec24948_5651_1_377 g)

@[reducible] noncomputable def ec24948_5651_1_461 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g)

@[reducible] noncomputable def ec24948_5651_1_464 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_194 g (ec24948_5651_1_417 g)

@[reducible] noncomputable def ec24948_5651_1_467 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_101 g (ec24948_5651_1_439 g)

@[reducible] noncomputable def ec24948_5651_1_468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_18 ec24948_5651_1_347 ec24948_5651_1_210

@[reducible] noncomputable def ec24948_5651_1_469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_17 ec24948_5651_1_347 ec24948_5651_1_223

@[reducible] noncomputable def ec24948_5651_1_471 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_457 g)

@[reducible] noncomputable def ec24948_5651_1_477 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_442 g T)

@[reducible] noncomputable def ec24948_5651_1_481 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_418 g) (ec24948_5651_1_89 T)

@[reducible] noncomputable def ec24948_5651_1_482 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_438 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_346 g T (ec24948_5651_1_345 g)

@[reducible] noncomputable def ec24948_5651_1_485 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_477 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g)

@[reducible] noncomputable def ec24948_5651_1_490 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_484 g T)

@[reducible] noncomputable def ec24948_5651_1_494 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_256 (ec24948_5651_1_286 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec24948_5651_1_226)

@[reducible] noncomputable def ec24948_5651_1_495 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_220 T (ec24948_5651_1_443 g)

@[reducible] noncomputable def ec24948_5651_1_497 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_256 (ec24948_5651_1_286 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec24948_5651_1_226)

@[reducible] noncomputable def ec24948_5651_1_499 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_256 (ec24948_5651_1_286 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226)

@[reducible] noncomputable def ec24948_5651_1_500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_256 (ec24948_5651_1_286 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226)

@[reducible] noncomputable def ec24948_5651_1_501 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_256 (ec24948_5651_1_286 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226)

@[reducible] noncomputable def ec24948_5651_1_503 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_256 (ec24948_5651_1_286 (ec24948_5651_1_26 g) ec24948_5651_1_226)

@[reducible] noncomputable def ec24948_5651_1_504 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_270 ec24948_5651_1_292 (ec24948_5651_1_260 g T)

@[reducible] noncomputable def ec24948_5651_1_505 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_145 (ec24948_5651_1_149 (ec24948_5651_1_253 (ec24948_5651_1_48 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec24948_5651_1_89 T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_509 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec24948_5651_1_484 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec24948_5651_1_512 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_477 g T ec24948_5651_1_131

@[reducible] noncomputable def ec24948_5651_1_526 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_481 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_527 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec24948_5651_1_41) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec24948_5651_1_41 (ec24948_5651_1_442 g T) (ec24948_5651_1_207 g T)

@[reducible] noncomputable def ec24948_5651_1_532 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_398 T (ec24948_5651_1_195 (ec24948_5651_1_283 g T))

@[reducible] noncomputable def ec24948_5651_1_535 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_485 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_5651_1_539 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_5651_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec24948_5651_1_30 ec24948_5651_1_460 ec24948_5651_1_212

@[reducible] noncomputable def ec24948_5651_1_541 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_499 g ec24948_5651_1_200

@[reducible] noncomputable def ec24948_5651_1_542 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_497 g ec24948_5651_1_201

@[reducible] noncomputable def ec24948_5651_1_543 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_500 g ec24948_5651_1_201

@[reducible] noncomputable def ec24948_5651_1_544 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_499 g ec24948_5651_1_201

@[reducible] noncomputable def ec24948_5651_1_548 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_346 g T (ec24948_5651_1_446 g)

@[reducible] noncomputable def ec24948_5651_1_549 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_176 g (ec24948_5651_1_512 g T)

@[reducible] noncomputable def ec24948_5651_1_551 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_179 g (ec24948_5651_1_512 g T)

@[reducible] noncomputable def ec24948_5651_1_553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T)

@[reducible] noncomputable def ec24948_5651_1_554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_499 g ec24948_5651_1_232

@[reducible] noncomputable def ec24948_5651_1_560 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_499 g ec24948_5651_1_241

@[reducible] noncomputable def ec24948_5651_1_561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_500 g ec24948_5651_1_241

@[reducible] noncomputable def ec24948_5651_1_563 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_5651_1_548 g T)

@[reducible] noncomputable def ec24948_5651_1_564 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_494 g ec24948_5651_1_241

@[reducible] noncomputable def ec24948_5651_1_565 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_256 (ec24948_5651_1_286 (ec24948_5651_1_260 g T) ec24948_5651_1_226)

@[reducible] noncomputable def ec24948_5651_1_567 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_501 g ec24948_5651_1_232

@[reducible] noncomputable def ec24948_5651_1_568 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_501 g ec24948_5651_1_235

@[reducible] noncomputable def ec24948_5651_1_569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_499 g ec24948_5651_1_235

@[reducible] noncomputable def ec24948_5651_1_572 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_497 g ec24948_5651_1_241

@[reducible] noncomputable def ec24948_5651_1_573 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_501 g ec24948_5651_1_241

@[reducible] noncomputable def ec24948_5651_1_575 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_503 g ec24948_5651_1_241

@[reducible] noncomputable def ec24948_5651_1_576 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_270 ec24948_5651_1_410 (ec24948_5651_1_260 g T)

@[reducible] noncomputable def ec24948_5651_1_578 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_346 g T (ec24948_5651_1_464 g)

@[reducible] noncomputable def ec24948_5651_1_582 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_149 (ec24948_5651_1_535 g T)

@[reducible] noncomputable def ec24948_5651_1_586 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_406 (ec24948_5651_1_441 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


