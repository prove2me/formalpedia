-- Prove2me | Definitions.hex_2b.hex_21.Def_OAIQ844VE311
-- name    : OAIQ844VE311
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:01.260014+00:00
-- url     : https://prove2.me/theorems/2b21638f-5a06-5502-ac61-a510a8c0312d
-- title:
--   Definitions bundle OAIQ844VE311 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 448 declarations of OpenAI's Lean: 105 definitions and 343 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_221` and 65 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE297` and `OAIQ844VE298` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE328` and `OAIQ844VE329`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_66.hex_df.Def_OAIQ844VE297
import Definitions.hex_d2.hex_7b.Def_OAIQ844VE298

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec24948_3334_1_1849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_3334_1_1843 g a A)

theorem ec24948_3334_1_1850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_3334_1_1843 g a A)

theorem ec24948_3334_1_1854 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_3334_1_1843 g a A)

theorem ec24948_3334_1_1865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)

theorem ec24948_3334_1_1866 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)

theorem ec24948_3334_1_1867 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)

theorem ec24948_3334_1_1868 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)

theorem ec24948_3334_1_1870 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1871 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1872 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1873 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1876 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1877 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1878 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1879 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1880 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_3334_1_1869 g a A)

theorem ec24948_3334_1_1883 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) ec24948_3334_1_138 ec24948_3334_1_782 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_3334_1_138) (Nat.mul n ec24948_3334_1_782) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1870 g a A ec24948_3334_1_138 ec24948_3334_1_782

theorem ec24948_3334_1_1913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_3334_1_1905 g a A)

theorem ec24948_3334_1_1914 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_3334_1_1905 g a A)

theorem ec24948_3334_1_1917 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_3334_1_1905 g a A)

theorem ec24948_3334_1_1918 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_3334_1_1905 g a A)

theorem ec24948_3334_1_1925 :
    @LT.lt.{0} Real Real.instLT ec24948_3334_1_214 ec24948_3334_1_145 :=
  ec24948_3334_1_245 ec24948_3334_1_776 (Nat.add ec24948_3334_1_564 ec24948_3334_1_590) ec24948_3334_1_214 ec24948_3334_1_145 ec24948_3334_1_325 (Nat.mul (nat_lit 100) ec24948_3334_1_396) (ec24948_3334_1_886 ec24948_3334_1_138 ec24948_3334_1_274 (nat_lit 69) (ec24948_3334_1_870 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec24948_3334_1_1609)) (ec24948_3334_1_884 ec24948_3334_1_87 ec24948_3334_1_396 (nat_lit 100) (ec24948_3334_1_875 ec24948_3334_1_116 ec24948_3334_1_87 ec24948_3334_1_677 ec24948_3334_1_873)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_3334_1_863 ec24948_3334_1_564 ec24948_3334_1_590 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_3334_1_863 ec24948_3334_1_214 ec24948_3334_1_538 ec24948_3334_1_346 ec24948_3334_1_375 (ec24948_3334_1_884 ec24948_3334_1_138 ec24948_3334_1_259 (nat_lit 69) (ec24948_3334_1_875 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec24948_3334_1_1609)) (ec24948_3334_1_886 ec24948_3334_1_527 ec24948_3334_1_309 (nat_lit 100) (ec24948_3334_1_870 ec24948_3334_1_52 ec24948_3334_1_527 ec24948_3334_1_349 ec24948_3334_1_1465)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_3334_1_863 ec24948_3334_1_548 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_3334_1_863 ec24948_3334_1_527 ec24948_3334_1_87 ec24948_3334_1_316 ec24948_3334_1_398 (ec24948_3334_1_875 ec24948_3334_1_52 ec24948_3334_1_527 ec24948_3334_1_349 ec24948_3334_1_1465) (ec24948_3334_1_870 ec24948_3334_1_116 ec24948_3334_1_87 ec24948_3334_1_677 ec24948_3334_1_873) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

theorem ec24948_3334_1_1933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) ec24948_3334_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_754) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_754 ec24948_3334_1_87 (ec24948_3334_1_1857 g a A) (ec24948_3334_1_1865 g a A)

theorem ec24948_3334_1_1934 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_754 (ec24948_3334_1_1857 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_754 ec24948_3334_1_87 (ec24948_3334_1_1857 g a A) (ec24948_3334_1_1865 g a A)

theorem ec24948_3334_1_1941 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_742 (ec24948_3334_1_1829 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_742 (ec24948_3334_1_1299 g a A) (ec24948_3334_1_1829 g a A) (ec24948_3334_1_1934 g a A)

theorem ec24948_3334_1_1944 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_723 (ec24948_3334_1_1821 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_723 (ec24948_3334_1_535 g) (ec24948_3334_1_1821 g a A) (ec24948_3334_1_1941 g a A)

theorem ec24948_3334_1_1945 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_3334_1_835 (Nat.add ec24948_3334_1_670 ec24948_3334_1_1111) (Bool.or Bool.true Bool.true) :=
  ec24948_3334_1_851 ec24948_3334_1_670 ec24948_3334_1_1111 Bool.true Bool.true (ec24948_3334_1_854 ec24948_3334_1_639 Bool.true (nat_lit 12799) (ec24948_3334_1_857 ec24948_3334_1_214 ec24948_3334_1_145 ec24948_3334_1_415 ec24948_3334_1_498 (ec24948_3334_1_1015 (nat_lit 69) ec24948_3334_1_1687) (ec24948_3334_1_853 ec24948_3334_1_87 ec24948_3334_1_465 (nat_lit 100) (ec24948_3334_1_838 ec24948_3334_1_185 ec24948_3334_1_87 ec24948_3334_1_621 ec24948_3334_1_841)) ec24948_3334_1_1925)) (ec24948_3334_1_851 ec24948_3334_1_647 ec24948_3334_1_805 Bool.true Bool.false (ec24948_3334_1_854 ec24948_3334_1_613 Bool.true (nat_lit 99) (ec24948_3334_1_857 ec24948_3334_1_211 ec24948_3334_1_140 ec24948_3334_1_400 ec24948_3334_1_467 (ec24948_3334_1_1015 (nat_lit 20493) ec24948_3334_1_1687) (ec24948_3334_1_853 ec24948_3334_1_89 ec24948_3334_1_433 (nat_lit 1280) (ec24948_3334_1_838 ec24948_3334_1_112 ec24948_3334_1_89 ec24948_3334_1_514 ec24948_3334_1_1433)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec24948_3334_1_192 ec24948_3334_1_624 (Nat.add ec24948_3334_1_606 ec24948_3334_1_610) ec24948_3334_1_211 ec24948_3334_1_140 (Nat.mul (nat_lit 20493) ec24948_3334_1_277) (Nat.mul (nat_lit 1280) ec24948_3334_1_353) (ec24948_3334_1_727 ec24948_3334_1_138 ec24948_3334_1_277 (nat_lit 20493) (ec24948_3334_1_714 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec24948_3334_1_1486)) (ec24948_3334_1_721 ec24948_3334_1_89 ec24948_3334_1_353 (nat_lit 1280) (ec24948_3334_1_704 ec24948_3334_1_66 ec24948_3334_1_89 ec24948_3334_1_331 ec24948_3334_1_1222)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_3334_1_711 ec24948_3334_1_606 ec24948_3334_1_610 Bool.true Bool.false (ec24948_3334_1_728 ec24948_3334_1_583 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_3334_1_711 ec24948_3334_1_211 ec24948_3334_1_144 ec24948_3334_1_314 ec24948_3334_1_432 (ec24948_3334_1_721 ec24948_3334_1_138 ec24948_3334_1_281 (nat_lit 20493) (ec24948_3334_1_704 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec24948_3334_1_1486)) (ec24948_3334_1_727 ec24948_3334_1_86 ec24948_3334_1_379 (nat_lit 12800) (ec24948_3334_1_714 ec24948_3334_1_113 ec24948_3334_1_86 ec24948_3334_1_512 ec24948_3334_1_709)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec24948_3334_1_168 ec24948_3334_1_780 (Nat.add ec24948_3334_1_592 ec24948_3334_1_629) ec24948_3334_1_211 ec24948_3334_1_144 (Nat.mul (nat_lit 20493) ec24948_3334_1_266) (Nat.mul (nat_lit 12800) ec24948_3334_1_383) (ec24948_3334_1_885 ec24948_3334_1_138 ec24948_3334_1_266 (nat_lit 20493) (ec24948_3334_1_868 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec24948_3334_1_1610)) (ec24948_3334_1_888 ec24948_3334_1_86 ec24948_3334_1_383 (nat_lit 12800) (ec24948_3334_1_866 ec24948_3334_1_102 ec24948_3334_1_86 ec24948_3334_1_684 ec24948_3334_1_861)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_3334_1_872 ec24948_3334_1_592 ec24948_3334_1_629 Bool.true Bool.false (ec24948_3334_1_883 ec24948_3334_1_549 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_3334_1_872 ec24948_3334_1_214 ec24948_3334_1_538 ec24948_3334_1_337 ec24948_3334_1_392 (ec24948_3334_1_888 ec24948_3334_1_138 ec24948_3334_1_251 (nat_lit 69) (ec24948_3334_1_866 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec24948_3334_1_1610)) (ec24948_3334_1_885 ec24948_3334_1_527 ec24948_3334_1_330 (nat_lit 100) (ec24948_3334_1_868 ec24948_3334_1_23 ec24948_3334_1_527 ec24948_3334_1_305 ec24948_3334_1_1464)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec24948_3334_1_883 ec24948_3334_1_601 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec24948_3334_1_872 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24948_3334_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24948_3334_1_86) ec24948_3334_1_397 ec24948_3334_1_442 (ec24948_3334_1_888 ec24948_3334_1_527 ec24948_3334_1_333 (nat_lit 594) (ec24948_3334_1_866 ec24948_3334_1_23 ec24948_3334_1_527 ec24948_3334_1_305 ec24948_3334_1_1464)) (ec24948_3334_1_885 ec24948_3334_1_86 ec24948_3334_1_414 (nat_lit 256) (ec24948_3334_1_868 ec24948_3334_1_102 ec24948_3334_1_86 ec24948_3334_1_684 ec24948_3334_1_861)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec24948_3334_1_728 ec24948_3334_1_578 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_3334_1_711 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_3334_1_86) ec24948_3334_1_89 ec24948_3334_1_440 ec24948_3334_1_321 (ec24948_3334_1_721 ec24948_3334_1_86 ec24948_3334_1_406 (nat_lit 10) (ec24948_3334_1_704 ec24948_3334_1_113 ec24948_3334_1_86 ec24948_3334_1_512 ec24948_3334_1_709)) (ec24948_3334_1_714 ec24948_3334_1_66 ec24948_3334_1_89 ec24948_3334_1_331 ec24948_3334_1_1222) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec24948_3334_1_854 ec24948_3334_1_788 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_3334_1_835 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24948_3334_1_152 ec24948_3334_1_89) ec24948_3334_1_80 ec24948_3334_1_664 ec24948_3334_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec24948_3334_1_835 ec24948_3334_1_152 ec24948_3334_1_89 ec24948_3334_1_507 ec24948_3334_1_435 (ec24948_3334_1_856 ec24948_3334_1_87 ec24948_3334_1_460 (nat_lit 10) (ec24948_3334_1_837 ec24948_3334_1_185 ec24948_3334_1_87 ec24948_3334_1_621 ec24948_3334_1_841)) (ec24948_3334_1_837 ec24948_3334_1_112 ec24948_3334_1_89 ec24948_3334_1_514 ec24948_3334_1_1433)) (ec24948_3334_1_838 ec24948_3334_1_44 ec24948_3334_1_80 ec24948_3334_1_312 ec24948_3334_1_1587) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

theorem ec24948_3334_1_1951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_1325 g a A) ec24948_3334_1_1293 → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_1313 g a A) (ec24948_3334_1_1325 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1147 ec24948_3334_1_1293) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1878 g a A (ec24948_3334_1_1313 g a A) (ec24948_3334_1_1325 g a A) ec24948_3334_1_1147 ec24948_3334_1_1293 (ec24948_3334_1_1879 g a A (ec24948_3334_1_1299 g a A) ec24948_3334_1_1136 (nat_lit 65536) (ec24948_3334_1_1868 g a A ec24948_3334_1_742 (ec24948_3334_1_1299 g a A) (ec24948_3334_1_1829 g a A) (ec24948_3334_1_1934 g a A)))

theorem ec24948_3334_1_1952 :
    @LT.lt.{0} Real Real.instLT ec24948_3334_1_208 ec24948_3334_1_142 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec24948_3334_1_246 ec24948_3334_1_744 (Nat.add ec24948_3334_1_670 ec24948_3334_1_1111) ec24948_3334_1_208 ec24948_3334_1_142 (Nat.mul (nat_lit 5865) ec24948_3334_1_315) (Nat.mul (nat_lit 256) ec24948_3334_1_380) (ec24948_3334_1_853 ec24948_3334_1_138 ec24948_3334_1_315 (nat_lit 5865) (ec24948_3334_1_838 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec24948_3334_1_1655)) (ec24948_3334_1_856 ec24948_3334_1_80 ec24948_3334_1_380 (nat_lit 256) (ec24948_3334_1_837 ec24948_3334_1_44 ec24948_3334_1_80 ec24948_3334_1_312 ec24948_3334_1_1587)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec24948_3334_1_1945

theorem ec24948_3334_1_1958 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_661 g) ec24948_3334_1_1100 → @Eq.{1} Real (ec24948_3334_1_661 g) (ec24948_3334_1_535 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1125 ec24948_3334_1_1100) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1871 g a A (ec24948_3334_1_535 g) (ec24948_3334_1_661 g) ec24948_3334_1_1125 ec24948_3334_1_1100 (ec24948_3334_1_1868 g a A ec24948_3334_1_723 (ec24948_3334_1_535 g) (ec24948_3334_1_1821 g a A) (ec24948_3334_1_1941 g a A))

theorem ec24948_3334_1_1964 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_3334_1_1029 (Nat.add ec24948_3334_1_356 ec24948_3334_1_418) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_3334_1_1029 ec24948_3334_1_208 ec24948_3334_1_142 ec24948_3334_1_356 ec24948_3334_1_418 (ec24948_3334_1_1044 ec24948_3334_1_138 ec24948_3334_1_238 (nat_lit 5865) (ec24948_3334_1_1036 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec24948_3334_1_1650)) (ec24948_3334_1_1045 ec24948_3334_1_80 ec24948_3334_1_332 (nat_lit 256) (ec24948_3334_1_1030 ec24948_3334_1_13 ec24948_3334_1_80 ec24948_3334_1_350 ec24948_3334_1_1564)) ec24948_3334_1_1952

theorem ec24948_3334_1_1965 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_3334_1_1029 ec24948_3334_1_589 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_3334_1_1029 (Nat.add ec24948_3334_1_552 ec24948_3334_1_589) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_3334_1_1029 ec24948_3334_1_552 ec24948_3334_1_589 Bool.true Bool.false ec24948_3334_1_1964

theorem ec24948_3334_1_1969 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_694 (ec24948_3334_1_1818 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_694 ec24948_3334_1_95 (ec24948_3334_1_1818 g a A) (ec24948_3334_1_1944 g a A)

theorem ec24948_3334_1_1970 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) ec24948_3334_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_694) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_694 ec24948_3334_1_95 (ec24948_3334_1_1818 g a A) (ec24948_3334_1_1944 g a A)

theorem ec24948_3334_1_1971 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_694) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_694 ec24948_3334_1_95 (ec24948_3334_1_1818 g a A) (ec24948_3334_1_1944 g a A)

theorem ec24948_3334_1_1977 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_3334_1_1029 (Nat.add ec24948_3334_1_552 ec24948_3334_1_589) (Bool.or Bool.true Bool.false) :=
  ec24948_3334_1_1965 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_3334_1_1029 ec24948_3334_1_547 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_3334_1_1029 ec24948_3334_1_80 ec24948_3334_1_688 ec24948_3334_1_342 ec24948_3334_1_417 (ec24948_3334_1_1036 ec24948_3334_1_13 ec24948_3334_1_80 ec24948_3334_1_350 ec24948_3334_1_1564) (ec24948_3334_1_1030 ec24948_3334_1_114 ec24948_3334_1_688 ec24948_3334_1_510 ec24948_3334_1_1038) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec24948_3334_1_668 Bool.false (nat_lit 10000000000) (nat_lit 1) ec24948_3334_1_595)))

theorem ec24948_3334_1_1985 :
    @LT.lt.{0} Real Real.instLT ec24948_3334_1_208 ec24948_3334_1_706 :=
  ec24948_3334_1_261 ec24948_3334_1_950 (Nat.add ec24948_3334_1_552 ec24948_3334_1_589) ec24948_3334_1_208 ec24948_3334_1_706 ec24948_3334_1_320 (Nat.mul (nat_lit 256) ec24948_3334_1_377) (ec24948_3334_1_1045 ec24948_3334_1_138 ec24948_3334_1_262 (nat_lit 5865) (ec24948_3334_1_1030 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec24948_3334_1_1650)) (ec24948_3334_1_1044 ec24948_3334_1_688 ec24948_3334_1_377 (nat_lit 256) (ec24948_3334_1_1036 ec24948_3334_1_114 ec24948_3334_1_688 ec24948_3334_1_510 ec24948_3334_1_1038)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec24948_3334_1_1977

theorem ec24948_3334_1_1990 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_661 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_683) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_683 (ec24948_3334_1_661 g) (ec24948_3334_1_1813 g a A) (ec24948_3334_1_1969 g a A)

theorem ec24948_3334_1_1991 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_683 (ec24948_3334_1_1813 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_683 (ec24948_3334_1_661 g) (ec24948_3334_1_1813 g a A) (ec24948_3334_1_1969 g a A)

theorem ec24948_3334_1_1992 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_661 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_683) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_683 (ec24948_3334_1_661 g) (ec24948_3334_1_1813 g a A) (ec24948_3334_1_1969 g a A)

theorem ec24948_3334_1_1995 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1034 g) (Nat.add ec24948_3334_1_356 ec24948_3334_1_445) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_3334_1_1034 g) ec24948_3334_1_208 ec24948_3334_1_706 ec24948_3334_1_356 ec24948_3334_1_445 (ec24948_3334_1_1042 g ec24948_3334_1_138 ec24948_3334_1_238 (nat_lit 5865) (ec24948_3334_1_1033 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec24948_3334_1_1647 g))) (ec24948_3334_1_1039 g ec24948_3334_1_688 ec24948_3334_1_417 (nat_lit 256) (ec24948_3334_1_1028 g ec24948_3334_1_114 ec24948_3334_1_688 (ec24948_3334_1_519 g) (ec24948_3334_1_1031 g))) ec24948_3334_1_1985

theorem ec24948_3334_1_1997 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1034 g) ec24948_3334_1_588 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1034 g) (Nat.add ec24948_3334_1_582 ec24948_3334_1_588) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_3334_1_1034 g) ec24948_3334_1_582 ec24948_3334_1_588 Bool.true Bool.false (ec24948_3334_1_1995 g)

theorem ec24948_3334_1_2012 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_95) ec24948_3334_1_1107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_661 g) ec24948_3334_1_95)) (Nat.add ec24948_3334_1_1102 ec24948_3334_1_1107) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1872 g a A (ec24948_3334_1_661 g) ec24948_3334_1_95 ec24948_3334_1_1102 ec24948_3334_1_1107 (ec24948_3334_1_1990 g a A)

theorem ec24948_3334_1_2016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_662 (ec24948_3334_1_1794 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_662 (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1794 g a A) (ec24948_3334_1_1991 g a A)

theorem ec24948_3334_1_2017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_1256 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_662) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_662 (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1794 g a A) (ec24948_3334_1_1991 g a A)

theorem ec24948_3334_1_2018 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_1256 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_662) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_662 (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1794 g a A) (ec24948_3334_1_1991 g a A)

theorem ec24948_3334_1_2032 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_1121 g a A) ec24948_3334_1_952 → @Eq.{1} Real (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1121 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1089 ec24948_3334_1_952) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1877 g a A (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1121 g a A) ec24948_3334_1_1089 ec24948_3334_1_952 (ec24948_3334_1_2017 g a A)

theorem ec24948_3334_1_2035 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_644 (ec24948_3334_1_1791 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_644 (ec24948_3334_1_93 g) (ec24948_3334_1_1791 g a A) (ec24948_3334_1_2016 g a A)

theorem ec24948_3334_1_2036 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_93 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_644) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_644 (ec24948_3334_1_93 g) (ec24948_3334_1_1791 g a A) (ec24948_3334_1_2016 g a A)

theorem ec24948_3334_1_2037 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_93 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_644) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_644 (ec24948_3334_1_93 g) (ec24948_3334_1_1791 g a A) (ec24948_3334_1_2016 g a A)

theorem ec24948_3334_1_2045 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_95 ec24948_3334_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1146 ec24948_3334_1_1109) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1871 g a A ec24948_3334_1_106 ec24948_3334_1_95 ec24948_3334_1_1146 ec24948_3334_1_1109 (ec24948_3334_1_1875 g a A ec24948_3334_1_87 ec24948_3334_1_1146 (ec24948_3334_1_1933 g a A)) (ec24948_3334_1_1970 g a A)

theorem ec24948_3334_1_2046 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1146 ec24948_3334_1_1109) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2045 g a A ec24948_3334_1_34

theorem ec24948_3334_1_2053 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1524) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1524 Bool.false (nat_lit 1638399) (ec24948_3334_1_2046 g a A)

theorem ec24948_3334_1_2059 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_616) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_616 (ec24948_3334_1_924 g) (ec24948_3334_1_1775 g a A) (ec24948_3334_1_2035 g a A)

theorem ec24948_3334_1_2060 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_924 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_616) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_616 (ec24948_3334_1_924 g) (ec24948_3334_1_1775 g a A) (ec24948_3334_1_2035 g a A)

theorem ec24948_3334_1_2061 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_616 (ec24948_3334_1_1775 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_616 (ec24948_3334_1_924 g) (ec24948_3334_1_1775 g a A) (ec24948_3334_1_2035 g a A)

theorem ec24948_3334_1_2069 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1526 ec24948_3334_1_1644) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1526 ec24948_3334_1_1644 Bool.false Bool.false (ec24948_3334_1_2053 g a A)

theorem ec24948_3334_1_2073 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_93 g)) ec24948_3334_1_1080 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_924 g) (ec24948_3334_1_93 g))) (Nat.add ec24948_3334_1_1063 ec24948_3334_1_1080) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1872 g a A (ec24948_3334_1_924 g) (ec24948_3334_1_93 g) ec24948_3334_1_1063 ec24948_3334_1_1080 (ec24948_3334_1_2060 g a A)

theorem ec24948_3334_1_2077 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_1004 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_598) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_598 (ec24948_3334_1_1004 g) (ec24948_3334_1_1761 g a A) (ec24948_3334_1_2061 g a A)

theorem ec24948_3334_1_2078 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_598 (ec24948_3334_1_1761 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_598 (ec24948_3334_1_1004 g) (ec24948_3334_1_1761 g a A) (ec24948_3334_1_2061 g a A)

theorem ec24948_3334_1_2079 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_1004 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_598) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_598 (ec24948_3334_1_1004 g) (ec24948_3334_1_1761 g a A) (ec24948_3334_1_2061 g a A)

theorem ec24948_3334_1_2093 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_1299 g a A) ec24948_3334_1_1138 → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_1004 g) (ec24948_3334_1_1299 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1054 ec24948_3334_1_1138) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1878 g a A (ec24948_3334_1_1004 g) (ec24948_3334_1_1299 g a A) ec24948_3334_1_1054 ec24948_3334_1_1138 (ec24948_3334_1_2077 g a A)

theorem ec24948_3334_1_2095 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_752 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_577) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_577 (ec24948_3334_1_752 g) (ec24948_3334_1_1737 g a A) (ec24948_3334_1_2078 g a A)

theorem ec24948_3334_1_2096 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_752 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_577) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_577 (ec24948_3334_1_752 g) (ec24948_3334_1_1737 g a A) (ec24948_3334_1_2078 g a A)

theorem ec24948_3334_1_2097 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_577 (ec24948_3334_1_1737 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_577 (ec24948_3334_1_752 g) (ec24948_3334_1_1737 g a A) (ec24948_3334_1_2078 g a A)

theorem ec24948_3334_1_2099 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_661 g) (ec24948_3334_1_535 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1125 ec24948_3334_1_1100) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1958 g a A (ec24948_3334_1_1992 g a A)

theorem ec24948_3334_1_2103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1125 ec24948_3334_1_1100) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2099 g a A (ec24948_3334_1_1384 g)

theorem ec24948_3334_1_2112 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_777 g) ec24948_3334_1_1022 → @Eq.{1} Real (ec24948_3334_1_777 g) (ec24948_3334_1_752 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1041 ec24948_3334_1_1022) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1871 g a A (ec24948_3334_1_752 g) (ec24948_3334_1_777 g) ec24948_3334_1_1041 ec24948_3334_1_1022 (ec24948_3334_1_2096 g a A)

theorem ec24948_3334_1_2113 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1518) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1518 Bool.false (nat_lit 1638399) (ec24948_3334_1_2103 g a A)

theorem ec24948_3334_1_2114 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_777 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_562) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_562 (ec24948_3334_1_777 g) (ec24948_3334_1_1719 g a A) (ec24948_3334_1_2097 g a A)

theorem ec24948_3334_1_2115 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_562 (ec24948_3334_1_1719 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_562 (ec24948_3334_1_777 g) (ec24948_3334_1_1719 g a A) (ec24948_3334_1_2097 g a A)

theorem ec24948_3334_1_2116 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_777 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_562) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_562 (ec24948_3334_1_777 g) (ec24948_3334_1_1719 g a A) (ec24948_3334_1_2097 g a A)

theorem ec24948_3334_1_2126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_661 g) ec24948_3334_1_95)) (Nat.add ec24948_3334_1_1102 ec24948_3334_1_1107) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2012 g a A (ec24948_3334_1_1971 g a A)

theorem ec24948_3334_1_2134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_93 g) ec24948_3334_1_1079 → @LE.le.{0} Real Real.instLE (ec24948_3334_1_777 g) (ec24948_3334_1_93 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1025 ec24948_3334_1_1079) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1874 g a A (ec24948_3334_1_777 g) (ec24948_3334_1_93 g) ec24948_3334_1_1025 ec24948_3334_1_1079 (ec24948_3334_1_2116 g a A)

theorem ec24948_3334_1_2138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_1286 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_539) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_539 (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1672 g a A) (ec24948_3334_1_2115 g a A)

theorem ec24948_3334_1_2139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_1286 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_539) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_539 (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1672 g a A) (ec24948_3334_1_2115 g a A)

theorem ec24948_3334_1_2140 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_539 (ec24948_3334_1_1672 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_539 (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1672 g a A) (ec24948_3334_1_2115 g a A)

theorem ec24948_3334_1_2143 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_924 g) ec24948_3334_1_1065 → @Eq.{1} Real (ec24948_3334_1_924 g) (ec24948_3334_1_713 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1517 ec24948_3334_1_1065) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1871 g a A (ec24948_3334_1_713 g) (ec24948_3334_1_924 g) ec24948_3334_1_1517 ec24948_3334_1_1065 (ec24948_3334_1_2126 g a A)

theorem ec24948_3334_1_2154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) ec24948_3334_1_198 ec24948_3334_1_798 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1286 g a A) ec24948_3334_1_198) (Nat.add ec24948_3334_1_1000 ec24948_3334_1_798) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1880 g a A (ec24948_3334_1_1286 g a A) ec24948_3334_1_198 ec24948_3334_1_1000 ec24948_3334_1_798 (ec24948_3334_1_2139 g a A)

theorem ec24948_3334_1_2155 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_524) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_524 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1652 g a A) (ec24948_3334_1_2140 g a A)

theorem ec24948_3334_1_2156 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_524) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_524 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1652 g a A) (ec24948_3334_1_2140 g a A)

theorem ec24948_3334_1_2157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_524 (ec24948_3334_1_1652 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_524 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1652 g a A) (ec24948_3334_1_2140 g a A)

theorem ec24948_3334_1_2159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_1271 g a A) ec24948_3334_1_1429 → @Eq.{1} Real (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1271 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1001 ec24948_3334_1_1429) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1877 g a A (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1271 g a A) ec24948_3334_1_1001 ec24948_3334_1_1429 (ec24948_3334_1_2138 g a A)

theorem ec24948_3334_1_2169 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_1004 g) (ec24948_3334_1_1299 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1054 ec24948_3334_1_1138) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2093 g a A (ec24948_3334_1_1867 g a A ec24948_3334_1_742 (ec24948_3334_1_1299 g a A) (ec24948_3334_1_1829 g a A) (ec24948_3334_1_1934 g a A))

theorem ec24948_3334_1_2171 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 100000) ec24948_3334_1_981) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1879 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_3334_1_981 (nat_lit 100000) (ec24948_3334_1_2155 g a A)

theorem ec24948_3334_1_2173 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_506) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_506 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1638 g a A) (ec24948_3334_1_2157 g a A)

theorem ec24948_3334_1_2174 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_506 (ec24948_3334_1_1638 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_506 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1638 g a A) (ec24948_3334_1_2157 g a A)

theorem ec24948_3334_1_2175 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_506) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_506 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1638 g a A) (ec24948_3334_1_2157 g a A)

theorem ec24948_3334_1_2211 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_752 g) ec24948_3334_1_1046 → @Eq.{1} Real (ec24948_3334_1_752 g) (ec24948_3334_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_997 ec24948_3334_1_1046) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1871 g a A (ec24948_3334_1_83 g) (ec24948_3334_1_752 g) ec24948_3334_1_997 ec24948_3334_1_1046 (ec24948_3334_1_2171 g a A)

theorem ec24948_3334_1_2213 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_3334_1_984 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_961 ec24948_3334_1_984) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1874 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_3334_1_961 ec24948_3334_1_984 (ec24948_3334_1_2173 g a A)

theorem ec24948_3334_1_2214 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_1256 g a A) ec24948_3334_1_1096 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1256 g a A)) (Nat.add ec24948_3334_1_967 ec24948_3334_1_1096) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1880 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1256 g a A) ec24948_3334_1_967 ec24948_3334_1_1096 (ec24948_3334_1_2175 g a A)

theorem ec24948_3334_1_2215 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_459) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_459 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1618 g a A) (ec24948_3334_1_2174 g a A)

theorem ec24948_3334_1_2216 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_459) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_459 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1618 g a A) (ec24948_3334_1_2174 g a A)

theorem ec24948_3334_1_2217 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_459 (ec24948_3334_1_1618 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_459 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1618 g a A) (ec24948_3334_1_2174 g a A)

theorem ec24948_3334_1_2227 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_3334_1_967 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_941 ec24948_3334_1_967) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1874 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_3334_1_941 ec24948_3334_1_967 (ec24948_3334_1_2216 g a A)

theorem ec24948_3334_1_2228 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_447 (ec24948_3334_1_1454 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_447 (ec24948_3334_1_1114 g a A) (ec24948_3334_1_1454 g) (ec24948_3334_1_2217 g a A)

theorem ec24948_3334_1_2229 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_1114 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_447) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_447 (ec24948_3334_1_1114 g a A) (ec24948_3334_1_1454 g) (ec24948_3334_1_2217 g a A)

theorem ec24948_3334_1_2230 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_1114 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_447) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_447 (ec24948_3334_1_1114 g a A) (ec24948_3334_1_1454 g) (ec24948_3334_1_2217 g a A)

theorem ec24948_3334_1_2247 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_3334_1_1114 g a A)) (Nat.mul (nat_lit 2) ec24948_3334_1_929) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1870 g a A (ec24948_3334_1_1114 g a A) ec24948_3334_1_929 (nat_lit 2) (ec24948_3334_1_2230 g a A)

theorem ec24948_3334_1_2248 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_378) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_378 ec24948_3334_1_668 (ec24948_3334_1_1218 g) (ec24948_3334_1_2228 g a A)

theorem ec24948_3334_1_2249 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) ec24948_3334_1_668 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_378) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_378 ec24948_3334_1_668 (ec24948_3334_1_1218 g) (ec24948_3334_1_2228 g a A)

theorem ec24948_3334_1_2250 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_378 (ec24948_3334_1_1218 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_378 ec24948_3334_1_668 (ec24948_3334_1_1218 g) (ec24948_3334_1_2228 g a A)

theorem ec24948_3334_1_2261 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_347) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_347 ec24948_3334_1_92 (ec24948_3334_1_1120 g) (ec24948_3334_1_2250 g a A)

theorem ec24948_3334_1_2262 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) ec24948_3334_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_347) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_347 ec24948_3334_1_92 (ec24948_3334_1_1120 g) (ec24948_3334_1_2250 g a A)

theorem ec24948_3334_1_2263 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_347 (ec24948_3334_1_1120 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_347 ec24948_3334_1_92 (ec24948_3334_1_1120 g) (ec24948_3334_1_2250 g a A)

theorem ec24948_3334_1_2264 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_862 → @LE.le.{0} Real Real.instLE ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_918 ec24948_3334_1_862) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1874 g a A ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_918 ec24948_3334_1_862 (ec24948_3334_1_2248 g a A)

theorem ec24948_3334_1_2279 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_247 (ec24948_3334_1_1051 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_247 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_1051 g) (ec24948_3334_1_2263 g a A)

theorem ec24948_3334_1_2280 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_247) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_247 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_1051 g) (ec24948_3334_1_2263 g a A)

theorem ec24948_3334_1_2281 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_247) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_247 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_1051 g) (ec24948_3334_1_2263 g a A)

theorem ec24948_3334_1_2282 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) ec24948_3334_1_158 ec24948_3334_1_1150 → @Eq.{1} Real ec24948_3334_1_92 ec24948_3334_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_900 ec24948_3334_1_1150) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1877 g a A ec24948_3334_1_92 ec24948_3334_1_158 ec24948_3334_1_900 ec24948_3334_1_1150 (ec24948_3334_1_2261 g a A)

theorem ec24948_3334_1_2290 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_924 g) (ec24948_3334_1_93 g))) (Nat.add ec24948_3334_1_1063 ec24948_3334_1_1080) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2073 g a A (ec24948_3334_1_2037 g a A)

theorem ec24948_3334_1_2291 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_90 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_161) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_161 (ec24948_3334_1_90 g) (ec24948_3334_1_930 g) (ec24948_3334_1_2279 g a A)

theorem ec24948_3334_1_2292 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_90 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_161) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_161 (ec24948_3334_1_90 g) (ec24948_3334_1_930 g) (ec24948_3334_1_2279 g a A)

theorem ec24948_3334_1_2293 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_161 (ec24948_3334_1_930 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_161 (ec24948_3334_1_90 g) (ec24948_3334_1_930 g) (ec24948_3334_1_2279 g a A)

theorem ec24948_3334_1_2294 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) ec24948_3334_1_198 ec24948_3334_1_798 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198) (Nat.add ec24948_3334_1_862 ec24948_3334_1_798) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1880 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198 ec24948_3334_1_862 ec24948_3334_1_798 (ec24948_3334_1_2280 g a A)

theorem ec24948_3334_1_2295 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_949 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_876 ec24948_3334_1_949) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1874 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_876 ec24948_3334_1_949 (ec24948_3334_1_2281 g a A)

theorem ec24948_3334_1_2298 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6553600001276917964800) ec24948_3334_1_770 (Nat.add (Nat.add ec24948_3334_1_1882 ec24948_3334_1_1923) (Nat.mul (Nat.succ n) (Nat.add (ec24948_3334_1_781 ec24948_3334_1_447) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (Nat.add ec24948_3334_1_1882 ec24948_3334_1_1923) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_1114 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) (Nat.add ec24948_3334_1_1882 ec24948_3334_1_1923) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_1114 g a A) (nat_lit 0) (ec24948_3334_1_781 ec24948_3334_1_447) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_3334_1_1869 g a A)) (ec24948_3334_1_2229 g a A)

theorem ec24948_3334_1_2299 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6553600001276917964800) ec24948_3334_1_770 (Nat.add (Nat.add ec24948_3334_1_1882 ec24948_3334_1_1923) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec24948_3334_1_781 ec24948_3334_1_447) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (Nat.add ec24948_3334_1_1882 ec24948_3334_1_1923) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_1114 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2298 g a A (nat_lit 49)

theorem ec24948_3334_1_2300 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (Nat.add ec24948_3334_1_1882 ec24948_3334_1_1923) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_1114 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2299 g a A (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_3334_1_2312 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_90 g))) (Nat.mul (nat_lit 65536) ec24948_3334_1_850) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1879 g a A (ec24948_3334_1_90 g) ec24948_3334_1_850 (nat_lit 65536) (ec24948_3334_1_2291 g a A)

theorem ec24948_3334_1_2313 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) ec24948_3334_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_121) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_121 ec24948_3334_1_527 (ec24948_3334_1_658 g) (ec24948_3334_1_2293 g a A)

theorem ec24948_3334_1_2314 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_121 (ec24948_3334_1_658 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_121 ec24948_3334_1_527 (ec24948_3334_1_658 g) (ec24948_3334_1_2293 g a A)

theorem ec24948_3334_1_2315 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_121) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_121 ec24948_3334_1_527 (ec24948_3334_1_658 g) (ec24948_3334_1_2293 g a A)

theorem ec24948_3334_1_2316 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) ec24948_3334_1_92 ec24948_3334_1_903 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_90 g) ec24948_3334_1_92) (Nat.add ec24948_3334_1_833 ec24948_3334_1_903) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1880 g a A (ec24948_3334_1_90 g) ec24948_3334_1_92 ec24948_3334_1_833 ec24948_3334_1_903 (ec24948_3334_1_2292 g a A)

theorem ec24948_3334_1_2317 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_1004 g) ec24948_3334_1_1057 → @Eq.{1} Real (ec24948_3334_1_1004 g) (ec24948_3334_1_972 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1469 ec24948_3334_1_1057) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1871 g a A (ec24948_3334_1_972 g) (ec24948_3334_1_1004 g) ec24948_3334_1_1469 ec24948_3334_1_1057 (ec24948_3334_1_2290 g a A)

theorem ec24948_3334_1_2322 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (ec24948_3334_1_504 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 ec24948_3334_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A ec24948_3334_1_55 (ec24948_3334_1_504 g) ec24948_3334_1_302 (ec24948_3334_1_2314 g a A)

theorem ec24948_3334_1_2323 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_504 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 ec24948_3334_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A ec24948_3334_1_55 (ec24948_3334_1_504 g) ec24948_3334_1_302 (ec24948_3334_1_2314 g a A)

theorem ec24948_3334_1_2324 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A) ec24948_3334_1_55 ec24948_3334_1_302 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1866 g a A ec24948_3334_1_55 (ec24948_3334_1_504 g) ec24948_3334_1_302 (ec24948_3334_1_2314 g a A)

theorem ec24948_3334_1_2325 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_3334_1_527)) (Nat.mul (nat_lit 100) ec24948_3334_1_815) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1879 g a A ec24948_3334_1_527 ec24948_3334_1_815 (nat_lit 100) (ec24948_3334_1_2315 g a A)

theorem ec24948_3334_1_2327 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_317 g) ec24948_3334_1_1224 → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_151 g) (ec24948_3334_1_317 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_881 ec24948_3334_1_1224) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1878 g a A (ec24948_3334_1_151 g) (ec24948_3334_1_317 g) ec24948_3334_1_881 ec24948_3334_1_1224 (ec24948_3334_1_2312 g a A)

theorem ec24948_3334_1_2335 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_92 ec24948_3334_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_900 ec24948_3334_1_1150) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2282 g a A (ec24948_3334_1_1870 g a A ec24948_3334_1_87 ec24948_3334_1_1146 (nat_lit 2) (ec24948_3334_1_1933 g a A))

theorem ec24948_3334_1_2336 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_900 ec24948_3334_1_1150) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2335 g a A ec24948_3334_1_209

theorem ec24948_3334_1_2337 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_138) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1868 g a A (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553600001276917964800)) (ec24948_3334_1_2324 g a A)

theorem ec24948_3334_1_2338 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600001276917964800) ec24948_3334_1_770 (ec24948_3334_1_1862 g a A)) ec24948_3334_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1867 g a A (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553600001276917964800)) (ec24948_3334_1_2324 g a A)

theorem ec24948_3334_1_2339 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_504 g))) ec24948_3334_1_803 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1875 g a A (ec24948_3334_1_504 g) ec24948_3334_1_803 (ec24948_3334_1_2322 g a A)

theorem ec24948_3334_1_2340 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) ec24948_3334_1_217 ec24948_3334_1_797 → @LT.lt.{0} Real Real.instLT ec24948_3334_1_538 ec24948_3334_1_217 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_827 ec24948_3334_1_797) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1878 g a A ec24948_3334_1_538 ec24948_3334_1_217 ec24948_3334_1_827 ec24948_3334_1_797 (ec24948_3334_1_2325 g a A)

theorem ec24948_3334_1_2341 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_263 g) ec24948_3334_1_1266 → @Eq.{1} Real (ec24948_3334_1_504 g) (ec24948_3334_1_263 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_800 ec24948_3334_1_1266) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1877 g a A (ec24948_3334_1_504 g) (ec24948_3334_1_263 g) ec24948_3334_1_800 ec24948_3334_1_1266 (ec24948_3334_1_2323 g a A)

theorem ec24948_3334_1_2351 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec24948_3334_1_138) (Nat.mul (nat_lit 1048576) ec24948_3334_1_782) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1883 g a A (nat_lit 1048576) (ec24948_3334_1_2338 g a A)

theorem ec24948_3334_1_2352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_3334_1_138)) (Nat.mul (nat_lit 10000000000) ec24948_3334_1_787) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1879 g a A ec24948_3334_1_138 ec24948_3334_1_787 (nat_lit 10000000000) (ec24948_3334_1_2337 g a A)

theorem ec24948_3334_1_2353 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec24948_3334_1_138) (Nat.mul (nat_lit 70) ec24948_3334_1_782) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1883 g a A (nat_lit 70) (ec24948_3334_1_2338 g a A)

theorem ec24948_3334_1_2354 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1445) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1445 Bool.false (nat_lit 1638399) (ec24948_3334_1_2336 g a A)

theorem ec24948_3334_1_2355 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (ec24948_3334_1_777 g) (ec24948_3334_1_93 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1025 ec24948_3334_1_1079) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2134 g a A (ec24948_3334_1_2036 g a A)

theorem ec24948_3334_1_2356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (ec24948_3334_1_535 g) ec24948_3334_1_1122 → @Eq.{1} Real (ec24948_3334_1_535 g) (ec24948_3334_1_515 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_803 ec24948_3334_1_1122) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1871 g a A (ec24948_3334_1_515 g) (ec24948_3334_1_535 g) ec24948_3334_1_803 ec24948_3334_1_1122 (ec24948_3334_1_2339 g a A)

theorem ec24948_3334_1_2357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1025 ec24948_3334_1_1079) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2355 g a A (ec24948_3334_1_1178 g)

theorem ec24948_3334_1_2362 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_3334_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add (nat_lit 0) ec24948_3334_1_782) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1878 g a A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_3334_1_138 (nat_lit 0) ec24948_3334_1_782 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_3334_1_1869 g a A)) (ec24948_3334_1_2338 g a A)

theorem ec24948_3334_1_2363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add (nat_lit 0) ec24948_3334_1_782) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2362 g a A OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec24948_3334_1_2364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_87 ec24948_3334_1_527 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1145 ec24948_3334_1_818) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1877 g a A ec24948_3334_1_87 ec24948_3334_1_527 ec24948_3334_1_1145 ec24948_3334_1_818 (ec24948_3334_1_1868 g a A ec24948_3334_1_754 ec24948_3334_1_87 (ec24948_3334_1_1857 g a A) (ec24948_3334_1_1865 g a A)) (ec24948_3334_1_2313 g a A)

theorem ec24948_3334_1_2365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1145 ec24948_3334_1_818) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2364 g a A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec24948_3334_1_2366 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) ec24948_3334_1_668 ec24948_3334_1_917 → @Eq.{1} Real ec24948_3334_1_668 ec24948_3334_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_804 ec24948_3334_1_917) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1871 g a A ec24948_3334_1_219 ec24948_3334_1_668 ec24948_3334_1_804 ec24948_3334_1_917 (ec24948_3334_1_2352 g a A)

theorem ec24948_3334_1_2367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1440) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1440 Bool.false (nat_lit 1638399) (ec24948_3334_1_2357 g a A)

theorem ec24948_3334_1_2368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1656 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1461 ec24948_3334_1_1656) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1461 ec24948_3334_1_1656 Bool.false Bool.false (ec24948_3334_1_2354 g a A)

theorem ec24948_3334_1_2377 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399999499944130559)) ec24948_3334_1_796) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_796 Bool.true (nat_lit 1638399999499944130559) (ec24948_3334_1_2363 g a A)

theorem ec24948_3334_1_2378 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 4915199)) ec24948_3334_1_1417) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1417 Bool.false (nat_lit 4915199) (ec24948_3334_1_2365 g a A)

theorem ec24948_3334_1_2379 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_924 g) (ec24948_3334_1_713 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1517 ec24948_3334_1_1065) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2143 g a A (ec24948_3334_1_2059 g a A)

theorem ec24948_3334_1_2380 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1256 g a A)) (Nat.add ec24948_3334_1_967 ec24948_3334_1_1096) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2214 g a A (ec24948_3334_1_2018 g a A)

theorem ec24948_3334_1_2393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_777 g) (ec24948_3334_1_752 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1041 ec24948_3334_1_1022) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2112 g a A (ec24948_3334_1_2114 g a A)

theorem ec24948_3334_1_2394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1041 ec24948_3334_1_1022) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2393 g a A (ec24948_3334_1_768 g)

theorem ec24948_3334_1_2405 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1424) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1424 Bool.false (nat_lit 1638399) (ec24948_3334_1_2394 g a A)

theorem ec24948_3334_1_2406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1121 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1089 ec24948_3334_1_952) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2032 g a A (ec24948_3334_1_2247 g a A)

theorem ec24948_3334_1_2413 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_535 g) (ec24948_3334_1_515 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_803 ec24948_3334_1_1122) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2356 g a A (ec24948_3334_1_1867 g a A ec24948_3334_1_723 (ec24948_3334_1_535 g) (ec24948_3334_1_1821 g a A) (ec24948_3334_1_1941 g a A))

theorem ec24948_3334_1_2414 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_803 ec24948_3334_1_1122) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2413 g a A (ec24948_3334_1_508 g)

theorem ec24948_3334_1_2424 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1089 ec24948_3334_1_952) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2406 g a A (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1209 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_3334_1_1059 g a A)) (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1121 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec24948_3334_1_256 g (ec24948_3334_1_1209 g a A)) (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1315 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1209 g a A) (ec24948_3334_1_428 g) (ec24948_3334_1_1274 g a A) (ec24948_3334_1_1315 g a A) (ec24948_3334_1_77 g) (ec24948_3334_1_1212 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_138 (ec24948_3334_1_1274 g a A) (ec24948_3334_1_1274 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec24948_3334_1_1274 g a A)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24948_3334_1_1209 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1274 g a A) (ec24948_3334_1_428 g) (ec24948_3334_1_1315 g a A) (ec24948_3334_1_1212 g a A) (ec24948_3334_1_77 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1274 g a A) ec24948_3334_1_138 (ec24948_3334_1_1274 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec24948_3334_1_1274 g a A))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (nat_lit 2) (ec24948_3334_1_1059 g a A) (ec24948_3334_1_1114 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec24948_3334_1_1114 g a A))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_3334_1_1209 g a A) (ec24948_3334_1_1059 g a A) Bool.false (nat_lit 2) (nat_lit 0) (ec24948_3334_1_1203 g a A)))

theorem ec24948_3334_1_2425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1373) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1373 Bool.false (nat_lit 1638399) (ec24948_3334_1_2414 g a A)

theorem ec24948_3334_1_2426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_752 g) (ec24948_3334_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_997 ec24948_3334_1_1046) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2211 g a A (ec24948_3334_1_2095 g a A)

theorem ec24948_3334_1_2428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_997 ec24948_3334_1_1046) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2426 g a A (ec24948_3334_1_1289 g)

theorem ec24948_3334_1_2431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 24)) ec24948_3334_1_1423) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1423 Bool.false (nat_lit 24) (ec24948_3334_1_2424 g a A)

theorem ec24948_3334_1_2433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1425 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1396 ec24948_3334_1_1425) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1396 ec24948_3334_1_1425 Bool.false Bool.false (ec24948_3334_1_2425 g a A)

theorem ec24948_3334_1_2440 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1415) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1415 Bool.false (nat_lit 1638399) (ec24948_3334_1_2428 g a A)

theorem ec24948_3334_1_2443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1435 ec24948_3334_1_1460) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1435 ec24948_3334_1_1460 Bool.false Bool.false (ec24948_3334_1_2431 g a A)

theorem ec24948_3334_1_2445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1426 ec24948_3334_1_1523) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1426 ec24948_3334_1_1523 Bool.false Bool.false (ec24948_3334_1_2440 g a A)

theorem ec24948_3334_1_2459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_961 ec24948_3334_1_984) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2213 g a A (ec24948_3334_1_2156 g a A)

theorem ec24948_3334_1_2460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_961 ec24948_3334_1_984) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2459 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec24948_3334_1_2464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 163839999999)) ec24948_3334_1_1352) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1352 Bool.false (nat_lit 163839999999) (ec24948_3334_1_2460 g a A)

theorem ec24948_3334_1_2470 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_1004 g) (ec24948_3334_1_972 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1469 ec24948_3334_1_1057) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2317 g a A (ec24948_3334_1_2079 g a A)

theorem ec24948_3334_1_2475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1624 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1365 ec24948_3334_1_1624) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1365 ec24948_3334_1_1624 Bool.false Bool.false (ec24948_3334_1_2464 g a A)

theorem ec24948_3334_1_2476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_941 ec24948_3334_1_967) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2227 g a A (ec24948_3334_1_2175 g a A)

theorem ec24948_3334_1_2477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_941 ec24948_3334_1_967) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2476 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.KR_order g)

theorem ec24948_3334_1_2487 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 163839999974)) ec24948_3334_1_1328) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1328 Bool.false (nat_lit 163839999974) (ec24948_3334_1_2477 g a A)

theorem ec24948_3334_1_2519 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_876 ec24948_3334_1_949) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2295 g a A (ec24948_3334_1_2215 g a A)

theorem ec24948_3334_1_2520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_876 ec24948_3334_1_949) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2519 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g)

theorem ec24948_3334_1_2532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 163839999974)) ec24948_3334_1_1294) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1294 Bool.false (nat_lit 163839999974) (ec24948_3334_1_2520 g a A)

theorem ec24948_3334_1_2538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1286 g a A) ec24948_3334_1_198) (Nat.add ec24948_3334_1_1000 ec24948_3334_1_798) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2154 g a A (ec24948_3334_1_2351 g a A)

theorem ec24948_3334_1_2542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1316 ec24948_3334_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1316 ec24948_3334_1_1342 Bool.false Bool.false (ec24948_3334_1_2532 g a A)

theorem ec24948_3334_1_2543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_918 ec24948_3334_1_862) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2264 g a A (ec24948_3334_1_2280 g a A)

theorem ec24948_3334_1_2544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_918 ec24948_3334_1_862) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2543 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec24948_3334_1_2550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 163839999949)) ec24948_3334_1_1278) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1278 Bool.false (nat_lit 163839999949) (ec24948_3334_1_2544 g a A)

theorem ec24948_3334_1_2553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1271 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1001 ec24948_3334_1_1429) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2159 g a A (ec24948_3334_1_2380 g a A)

theorem ec24948_3334_1_2555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1001 ec24948_3334_1_1429) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2553 g a A (ec24948_3334_1_1269 g a A)

theorem ec24948_3334_1_2556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_90 g) ec24948_3334_1_92) (Nat.add ec24948_3334_1_833 ec24948_3334_1_903) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2316 g a A (ec24948_3334_1_2262 g a A)

theorem ec24948_3334_1_2558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1620 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1288 ec24948_3334_1_1620) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1288 ec24948_3334_1_1620 Bool.false Bool.false (ec24948_3334_1_2550 g a A)

theorem ec24948_3334_1_2559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 24)) ec24948_3334_1_1576) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1576 Bool.false (nat_lit 24) (ec24948_3334_1_2555 g a A)

theorem ec24948_3334_1_2562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1671 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1579 ec24948_3334_1_1671) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1579 ec24948_3334_1_1671 Bool.false Bool.false (ec24948_3334_1_2559 g a A)

theorem ec24948_3334_1_2564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_668 ec24948_3334_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_804 ec24948_3334_1_917) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2366 g a A (ec24948_3334_1_2249 g a A)

theorem ec24948_3334_1_2565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_804 ec24948_3334_1_917) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2564 g a A ec24948_3334_1_1043

theorem ec24948_3334_1_2567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 163839999949)) ec24948_3334_1_1258) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1258 Bool.false (nat_lit 163839999949) (ec24948_3334_1_2565 g a A)

theorem ec24948_3334_1_2568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_1313 g a A) (ec24948_3334_1_1325 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1147 ec24948_3334_1_1293) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1951 g a A (ec24948_3334_1_2538 g a A)

theorem ec24948_3334_1_2570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1869 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198) (Nat.add ec24948_3334_1_862 ec24948_3334_1_798) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2294 g a A (ec24948_3334_1_2351 g a A)

theorem ec24948_3334_1_2571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1426 ec24948_3334_1_1523) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2445 g a A (ec24948_3334_1_2113 g a A)

theorem ec24948_3334_1_2572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1436 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1270 ec24948_3334_1_1436) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1270 ec24948_3334_1_1436 Bool.false Bool.false (ec24948_3334_1_2567 g a A)

theorem ec24948_3334_1_2575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT ec24948_3334_1_538 ec24948_3334_1_217 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_827 ec24948_3334_1_797) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2340 g a A (ec24948_3334_1_2353 g a A)

theorem ec24948_3334_1_2576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_827 ec24948_3334_1_797) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2575 g a A OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec24948_3334_1_2577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 49151)) ec24948_3334_1_1220) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1220 Bool.true (nat_lit 49151) (ec24948_3334_1_2576 g a A)

theorem ec24948_3334_1_2578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_823 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1235 ec24948_3334_1_823) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1235 ec24948_3334_1_823 Bool.true Bool.true (ec24948_3334_1_2577 g a A)

theorem ec24948_3334_1_2594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1396 ec24948_3334_1_1425) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2433 g a A (ec24948_3334_1_2378 g a A)

theorem ec24948_3334_1_2595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1435 ec24948_3334_1_1460) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2443 g a A (ec24948_3334_1_2367 g a A)

theorem ec24948_3334_1_2623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_504 g) (ec24948_3334_1_263 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_800 ec24948_3334_1_1266) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2341 g a A (ec24948_3334_1_2556 g a A)

theorem ec24948_3334_1_2636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1526 ec24948_3334_1_1644) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2069 g a A (ec24948_3334_1_2594 g a A)

theorem ec24948_3334_1_2638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_151 g) (ec24948_3334_1_317 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_881 ec24948_3334_1_1224) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2327 g a A (ec24948_3334_1_2570 g a A)

theorem ec24948_3334_1_2642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1717 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1724 ec24948_3334_1_1717) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1724 ec24948_3334_1_1717 Bool.false Bool.false (ec24948_3334_1_2636 g a A)

theorem ec24948_3334_1_2662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1270 ec24948_3334_1_1436) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2572 g a A (ec24948_3334_1_2405 g a A)

theorem ec24948_3334_1_2667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1235 ec24948_3334_1_823) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2578 g a A (ec24948_3334_1_2377 g a A)

theorem ec24948_3334_1_2670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1316 ec24948_3334_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2542 g a A (ec24948_3334_1_2487 g a A)

theorem ec24948_3334_1_2671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1690 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1483 ec24948_3334_1_1690) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1483 ec24948_3334_1_1690 Bool.true Bool.false (ec24948_3334_1_2667 g a A)

theorem ec24948_3334_1_2684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1461 ec24948_3334_1_1656) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2368 g a A (ec24948_3334_1_2595 g a A)

theorem ec24948_3334_1_2691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1579 ec24948_3334_1_1671) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2562 g a A (ec24948_3334_1_2571 g a A)

theorem ec24948_3334_1_2707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1365 ec24948_3334_1_1624) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2475 g a A (ec24948_3334_1_2662 g a A)

theorem ec24948_3334_1_2708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1698 ec24948_3334_1_1740) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1698 ec24948_3334_1_1740 Bool.false Bool.false (ec24948_3334_1_2707 g a A)

theorem ec24948_3334_1_2710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1288 ec24948_3334_1_1620) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2558 g a A (ec24948_3334_1_2670 g a A)

theorem ec24948_3334_1_2722 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1724 ec24948_3334_1_1717) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2642 g a A (ec24948_3334_1_2684 g a A)

theorem ec24948_3334_1_2723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1831 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1804 ec24948_3334_1_1831) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1804 ec24948_3334_1_1831 Bool.false Bool.true (ec24948_3334_1_2722 g a A)

theorem ec24948_3334_1_2740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1483 ec24948_3334_1_1690) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2671 g a A (ec24948_3334_1_2710 g a A)

theorem ec24948_3334_1_2741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1806 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1738 ec24948_3334_1_1806) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1738 ec24948_3334_1_1806 Bool.true Bool.false (ec24948_3334_1_2740 g a A)

theorem ec24948_3334_1_2742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1698 ec24948_3334_1_1740) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2708 g a A (ec24948_3334_1_2691 g a A)

theorem ec24948_3334_1_2752 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1738 ec24948_3334_1_1806) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2741 g a A (ec24948_3334_1_2742 g a A)

theorem ec24948_3334_1_2753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1923 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1882 ec24948_3334_1_1923) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1882 ec24948_3334_1_1923 Bool.true Bool.true (ec24948_3334_1_2752 g a A)

theorem ec24948_3334_1_2763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_3334_1_1059 g a A) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_3334_1_1059 g a A) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_3334_1_1059 g a A) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_3334_1_1059 g a A) → @LE.le.{0} Real Real.instLE (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_1059 g a A)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_1059 g a A))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1086 g a A

theorem ec24948_3334_1_2766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A

theorem ec24948_3334_1_2767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g)) → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_980 g) (ec24948_3334_1_2761 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec24948_3334_1_2761 g a A) (ec24948_3334_1_980 g) h

@[reducible] noncomputable def ec24948_5067_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_70

@[reducible] noncomputable def ec24948_5067_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_70

@[reducible] noncomputable def ec24948_5067_1_101 :
    Nat :=
  ec24948_5067_1_92 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_106 :
    Nat :=
  ec24948_5067_1_93 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_112

@[reducible] noncomputable def ec24948_5067_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_109

@[reducible] noncomputable def ec24948_5067_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_100

@[reducible] noncomputable def ec24948_5067_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_100

@[reducible] noncomputable def ec24948_5067_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_98

@[reducible] noncomputable def ec24948_5067_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_105

@[reducible] noncomputable def ec24948_5067_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_98

@[reducible] noncomputable def ec24948_5067_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_112

@[reducible] noncomputable def ec24948_5067_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_109

@[reducible] noncomputable def ec24948_5067_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_105

@[reducible] noncomputable def ec24948_5067_1_145 :
    Nat :=
  ec24948_5067_1_92 ec24948_5067_1_5

@[reducible] noncomputable def ec24948_5067_1_146 :
    Nat :=
  ec24948_5067_1_141 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_147 :
    Nat :=
  ec24948_5067_1_124 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_148 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5067_1_101

@[reducible] noncomputable def ec24948_5067_1_153 :
    Nat :=
  ec24948_5067_1_138 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_157 :
    Nat :=
  ec24948_5067_1_120 (nat_lit 1)

theorem ec24948_5067_1_159 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec24948_5067_1_109), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 s ec24948_5067_1_109 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec24948_5067_1_109

@[reducible] noncomputable def ec24948_5067_1_161 :
    Nat :=
  ec24948_5067_1_139 (nat_lit 1)

theorem ec24948_5067_1_162 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec24948_5067_1_109) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec24948_5067_1_109 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec24948_5067_1_109

@[reducible] noncomputable def ec24948_5067_1_164 :
    Nat :=
  ec24948_5067_1_132 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_166 :
    Nat :=
  ec24948_5067_1_136 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_171 :
    Nat :=
  ec24948_5067_1_131 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_175 :
    Nat :=
  ec24948_5067_1_130 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_176 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_5067_1_106

@[reducible] noncomputable def ec24948_5067_1_177 :
    Nat :=
  ec24948_5067_1_122 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_151

@[reducible] noncomputable def ec24948_5067_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_151

@[reducible] noncomputable def ec24948_5067_1_188 :
    Nat :=
  ec24948_5067_1_132 ec24948_5067_1_0

@[reducible] noncomputable def ec24948_5067_1_190 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5067_1_175

@[reducible] noncomputable def ec24948_5067_1_192 :
    Nat :=
  ec24948_5067_1_185 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_196 :
    Nat :=
  Nat.mul (nat_lit 4675) ec24948_5067_1_147

@[reducible] noncomputable def ec24948_5067_1_199 :
    Nat :=
  ec24948_5067_1_138 ec24948_5067_1_35

@[reducible] noncomputable def ec24948_5067_1_200 :
    Nat :=
  Nat.mul (nat_lit 4675) ec24948_5067_1_164

@[reducible] noncomputable def ec24948_5067_1_202 :
    Nat :=
  Nat.mul (nat_lit 2125) ec24948_5067_1_161

@[reducible] noncomputable def ec24948_5067_1_210 :
    Nat :=
  ec24948_5067_1_124 ec24948_5067_1_2

@[reducible] noncomputable def ec24948_5067_1_213 :
    Nat :=
  ec24948_5067_1_141 ec24948_5067_1_0

@[reducible] noncomputable def ec24948_5067_1_214 :
    Nat :=
  Nat.mul (nat_lit 2253) ec24948_5067_1_171

@[reducible] noncomputable def ec24948_5067_1_215 :
    Nat :=
  ec24948_5067_1_130 ec24948_5067_1_2

@[reducible] noncomputable def ec24948_5067_1_216 :
    Nat :=
  ec24948_5067_1_136 ec24948_5067_1_14

@[reducible] noncomputable def ec24948_5067_1_221 :
    Nat :=
  Nat.mul (nat_lit 2253) ec24948_5067_1_166

@[reducible] noncomputable def ec24948_5067_1_223 :
    Nat :=
  Nat.mul (nat_lit 2253) ec24948_5067_1_147

@[reducible] noncomputable def ec24948_5067_1_225 :
    Nat :=
  ec24948_5067_1_184 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_226 :
    Nat :=
  ec24948_5067_1_131 ec24948_5067_1_14

@[reducible] noncomputable def ec24948_5067_1_227 :
    Nat :=
  Nat.mul (nat_lit 2125) ec24948_5067_1_177

@[reducible] noncomputable def ec24948_5067_1_228 :
    Nat :=
  ec24948_5067_1_122 ec24948_5067_1_28

@[reducible] noncomputable def ec24948_5067_1_230 :
    Nat :=
  ec24948_5067_1_139 ec24948_5067_1_28

@[reducible] noncomputable def ec24948_5067_1_233 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec24948_5067_1_148

@[reducible] noncomputable def ec24948_5067_1_238 :
    Nat → Nat :=
  Nat.add ec24948_5067_1_227

@[reducible] noncomputable def ec24948_5067_1_249 :
    Nat :=
  ec24948_5067_1_120 ec24948_5067_1_83

@[reducible] noncomputable def ec24948_5067_1_250 :
    Nat :=
  ec24948_5067_1_139 ec24948_5067_1_82

@[reducible] noncomputable def ec24948_5067_1_252 :
    Nat :=
  Nat.mul (nat_lit 64) ec24948_5067_1_230

@[reducible] noncomputable def ec24948_5067_1_254 :
    Nat :=
  ec24948_5067_1_122 ec24948_5067_1_82

@[reducible] noncomputable def ec24948_5067_1_255 :
    Nat :=
  ec24948_5067_1_130 ec24948_5067_1_84

@[reducible] noncomputable def ec24948_5067_1_258 :
    Nat :=
  Nat.mul (nat_lit 128) ec24948_5067_1_213

@[reducible] noncomputable def ec24948_5067_1_259 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_5067_1_225

@[reducible] noncomputable def ec24948_5067_1_260 :
    Nat :=
  ec24948_5067_1_131 ec24948_5067_1_68

@[reducible] noncomputable def ec24948_5067_1_263 :
    Nat :=
  Nat.mul (nat_lit 2125) ec24948_5067_1_225

@[reducible] noncomputable def ec24948_5067_1_265 :
    Nat :=
  ec24948_5067_1_141 ec24948_5067_1_65

@[reducible] noncomputable def ec24948_5067_1_266 :
    Nat :=
  ec24948_5067_1_124 ec24948_5067_1_84

@[reducible] noncomputable def ec24948_5067_1_271 :
    Nat :=
  ec24948_5067_1_132 ec24948_5067_1_65

@[reducible] noncomputable def ec24948_5067_1_274 :
    Nat :=
  Nat.mul (nat_lit 128) ec24948_5067_1_215

@[reducible] noncomputable def ec24948_5067_1_275 :
    Nat :=
  ec24948_5067_1_184 ec24948_5067_1_22

@[reducible] noncomputable def ec24948_5067_1_276 :
    Nat :=
  ec24948_5067_1_136 ec24948_5067_1_68

@[reducible] noncomputable def ec24948_5067_1_279 :
    Nat :=
  ec24948_5067_1_138 ec24948_5067_1_83

@[reducible] noncomputable def ec24948_5067_1_281 :
    Nat :=
  ec24948_5067_1_185 ec24948_5067_1_22

@[reducible] noncomputable def ec24948_5067_1_282 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 587583)) ec24948_5067_1_190

@[reducible] noncomputable def ec24948_5067_1_284 :
    Nat :=
  Nat.mul (nat_lit 64) ec24948_5067_1_260

@[reducible] noncomputable def ec24948_5067_1_285 :
    Nat :=
  Nat.mul (nat_lit 64) ec24948_5067_1_250

@[reducible] noncomputable def ec24948_5067_1_287 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_5067_1_249

@[reducible] noncomputable def ec24948_5067_1_292 :
    Nat :=
  ec24948_5067_1_185 ec24948_5067_1_79

@[reducible] noncomputable def ec24948_5067_1_294 :
    Nat :=
  Nat.mul (nat_lit 64) ec24948_5067_1_266

@[reducible] noncomputable def ec24948_5067_1_299 :
    Nat :=
  ec24948_5067_1_184 ec24948_5067_1_79

@[reducible] noncomputable def ec24948_5067_1_310 :
    Nat :=
  ec24948_5067_1_185 ec24948_5067_1_117

@[reducible] noncomputable def ec24948_5067_1_320 :
    Nat :=
  ec24948_5067_1_184 ec24948_5067_1_117

@[reducible] noncomputable def ec24948_5067_1_321 :
    Nat :=
  Nat.mul (nat_lit 64) ec24948_5067_1_292

theorem ec24948_5067_1_323 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240) b) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5067_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240

@[reducible] noncomputable def ec24948_5067_1_331 :
    Nat :=
  Nat.add ec24948_5067_1_176 ec24948_5067_1_145

@[reducible] noncomputable def ec24948_5067_1_351 :
    Nat :=
  Nat.add ec24948_5067_1_157 ec24948_5067_1_279

@[reducible] noncomputable def ec24948_5067_1_354 :
    Nat :=
  Nat.add ec24948_5067_1_210 ec24948_5067_1_255

@[reducible] noncomputable def ec24948_5067_1_355 :
    Nat :=
  Nat.add ec24948_5067_1_200 ec24948_5067_1_258

@[reducible] noncomputable def ec24948_5067_1_356 :
    Nat :=
  Nat.add ec24948_5067_1_188 ec24948_5067_1_265

@[reducible] noncomputable def ec24948_5067_1_360 :
    Nat :=
  Nat.add ec24948_5067_1_196 ec24948_5067_1_274

@[reducible] noncomputable def ec24948_5067_1_361 :
    Nat :=
  Nat.add ec24948_5067_1_216 ec24948_5067_1_276

@[reducible] noncomputable def ec24948_5067_1_362 :
    Nat :=
  Nat.add ec24948_5067_1_254 ec24948_5067_1_230

@[reducible] noncomputable def ec24948_5067_1_366 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec24948_5067_1_351

@[reducible] noncomputable def ec24948_5067_1_367 :
    Nat :=
  Nat.add ec24948_5067_1_287 ec24948_5067_1_199

theorem ec24948_5067_1_368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec24948_5067_1_328 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_5067_1_328 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec24948_5067_1_369 :
    Nat :=
  ec24948_5067_1_238 ec24948_5067_1_285

@[reducible] noncomputable def ec24948_5067_1_370 :
    Nat :=
  Nat.add ec24948_5067_1_221 ec24948_5067_1_284

@[reducible] noncomputable def ec24948_5067_1_372 :
    Nat :=
  Nat.add ec24948_5067_1_294 ec24948_5067_1_223

@[reducible] noncomputable def ec24948_5067_1_375 :
    Nat :=
  ec24948_5067_1_13 ec24948_5067_1_356

@[reducible] noncomputable def ec24948_5067_1_377 :
    Nat :=
  ec24948_5067_1_39 ec24948_5067_1_354

@[reducible] noncomputable def ec24948_5067_1_378 :
    Nat :=
  ec24948_5067_1_40 ec24948_5067_1_360

@[reducible] noncomputable def ec24948_5067_1_380 :
    Nat :=
  ec24948_5067_1_40 ec24948_5067_1_362

@[reducible] noncomputable def ec24948_5067_1_383 :
    Nat :=
  ec24948_5067_1_40 ec24948_5067_1_361

@[reducible] noncomputable def ec24948_5067_1_394 :
    Nat :=
  ec24948_5067_1_13 ec24948_5067_1_372

@[reducible] noncomputable def ec24948_5067_1_401 :
    Nat :=
  Nat.add ec24948_5067_1_259 ec24948_5067_1_310

@[reducible] noncomputable def ec24948_5067_1_402 :
    Nat :=
  Nat.add ec24948_5067_1_263 ec24948_5067_1_321

@[reducible] noncomputable def ec24948_5067_1_413 :
    Nat :=
  Nat.add ec24948_5067_1_299 ec24948_5067_1_320

@[reducible] noncomputable def ec24948_5067_1_414 :
    Nat :=
  ec24948_5067_1_40 ec24948_5067_1_401

theorem ec24948_5067_1_437 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400

theorem ec24948_5067_1_444 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400

theorem ec24948_5067_1_445 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400

theorem ec24948_5067_1_448 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400 ec24948_5067_1_112 ec24948_5067_1_400 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400

@[reducible] noncomputable def ec24948_5067_1_455 :
    Nat :=
  Nat.add ec24948_5067_1_282 ec24948_5067_1_377

theorem ec24948_5067_1_467 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g) ec24948_5067_1_71 (ec24948_5067_1_443 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g)

theorem ec24948_5067_1_469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_71 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g)

@[reducible] noncomputable def ec24948_5067_1_470 :
    Nat :=
  Nat.add ec24948_5067_1_413 ec24948_5067_1_281

theorem ec24948_5067_1_471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_71 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g)

@[reducible] noncomputable def ec24948_5067_1_476 :
    Nat :=
  ec24948_5067_1_40 ec24948_5067_1_470

theorem ec24948_5067_1_524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_491 g) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec24948_5067_1_491 g)) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5067_1_29 (ec24948_5067_1_491 g)

theorem ec24948_5067_1_525 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480

theorem ec24948_5067_1_527 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480

theorem ec24948_5067_1_528 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480 ec24948_5067_1_70 ec24948_5067_1_480 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480

@[reducible] noncomputable def ec24948_5067_1_530 :
    Nat :=
  Nat.add ec24948_5067_1_394 ec24948_5067_1_378

theorem ec24948_5067_1_540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_151 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g)

theorem ec24948_5067_1_542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g) ec24948_5067_1_151 (ec24948_5067_1_529 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g)

theorem ec24948_5067_1_543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g)

theorem ec24948_5067_1_544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_151 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g)

theorem ec24948_5067_1_545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_541 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_541 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5067_1_541 g)

theorem ec24948_5067_1_546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5067_1_541 g)

theorem ec24948_5067_1_547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_541 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_541 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5067_1_541 g)

theorem ec24948_5067_1_548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_541 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_541 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_5067_1_541 g)

theorem ec24948_5067_1_549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5067_1_541 g)

theorem ec24948_5067_1_550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g)

theorem ec24948_5067_1_552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_98 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g)

theorem ec24948_5067_1_553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g) ec24948_5067_1_98 (ec24948_5067_1_533 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g)

theorem ec24948_5067_1_554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_98 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g)

theorem ec24948_5067_1_564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_551 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_551 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5067_1_551 g)

theorem ec24948_5067_1_591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_573 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_18 (ec24948_5067_1_573 g)

theorem ec24948_5067_1_592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_574 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_574 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_20 (ec24948_5067_1_574 g)

theorem ec24948_5067_1_593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_576 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_576 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_20 (ec24948_5067_1_576 g)

theorem ec24948_5067_1_594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_571 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_18 (ec24948_5067_1_571 g)

theorem ec24948_5067_1_597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b b' c : Real}, @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_5067_1_573 g) → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_573 g) b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5067_1_16 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_5067_1_573 g)

@[reducible] noncomputable def ec24948_5067_1_599 :
    Nat :=
  Nat.add ec24948_5067_1_414 ec24948_5067_1_476

theorem ec24948_5067_1_602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_541 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5067_1_88) ec24948_5067_1_225 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_541 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_5067_1_88)) (Nat.mul n ec24948_5067_1_225) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_545 g ec24948_5067_1_88 ec24948_5067_1_225

theorem ec24948_5067_1_605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2415872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2415872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2415872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g)

theorem ec24948_5067_1_606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2415872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2415872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2415872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_100 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g)

theorem ec24948_5067_1_607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g) ec24948_5067_1_100 (ec24948_5067_1_577 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g)

theorem ec24948_5067_1_608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2415872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2415872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2415872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_100 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g)

theorem ec24948_5067_1_609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5067_1_604 g)

theorem ec24948_5067_1_610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_604 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_604 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5067_1_604 g)

theorem ec24948_5067_1_611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5067_1_604 g)

theorem ec24948_5067_1_612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_604 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_604 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5067_1_604 g)

theorem ec24948_5067_1_613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_105 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g)

theorem ec24948_5067_1_614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g) ec24948_5067_1_105 (ec24948_5067_1_603 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g)

theorem ec24948_5067_1_616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g)

theorem ec24948_5067_1_617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_105 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g)

theorem ec24948_5067_1_619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_615 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_615 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5067_1_615 g)

theorem ec24948_5067_1_620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_615 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_615 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5067_1_615 g)

theorem ec24948_5067_1_630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_21 (ec24948_5067_1_625 g T)

theorem ec24948_5067_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_10 (ec24948_5067_1_625 g T)

theorem ec24948_5067_1_632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_4 (ec24948_5067_1_625 g T)

theorem ec24948_5067_1_633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_604 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5067_1_88) ec24948_5067_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_604 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_5067_1_88)) (Nat.mul n ec24948_5067_1_147) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_610 g ec24948_5067_1_88 ec24948_5067_1_147

theorem ec24948_5067_1_634 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400 ec24948_5067_1_83 ec24948_5067_1_340 :=
  ec24948_5067_1_444 ec24948_5067_1_83 ec24948_5067_1_56 ec24948_5067_1_340 ec24948_5067_1_448

theorem ec24948_5067_1_638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_234 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) ec24948_5067_1_234) b) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_33 (ec24948_5067_1_625 g T) ec24948_5067_1_234

theorem ec24948_5067_1_647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_642 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_642 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_20 (ec24948_5067_1_642 g)

theorem ec24948_5067_1_648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_643 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_643 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_20 (ec24948_5067_1_643 g T)

theorem ec24948_5067_1_649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_645 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_645 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_20 (ec24948_5067_1_645 g T)

theorem ec24948_5067_1_651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g) ec24948_5067_1_36 (ec24948_5067_1_114 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g) ec24948_5067_1_36 (ec24948_5067_1_381 g) (ec24948_5067_1_114 g) (ec24948_5067_1_467 g)

theorem ec24948_5067_1_662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b b' c : Real}, @Eq.{1} Real (ec24948_5067_1_318 g T) (ec24948_5067_1_645 g T) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_645 g T) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_318 g T) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_11 (ec24948_5067_1_318 g T) (ec24948_5067_1_645 g T)

theorem ec24948_5067_1_672 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400 ec24948_5067_1_35 ec24948_5067_1_219 :=
  ec24948_5067_1_444 ec24948_5067_1_35 ec24948_5067_1_57 ec24948_5067_1_219 ec24948_5067_1_634

theorem ec24948_5067_1_675 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480 ec24948_5067_1_5 ec24948_5067_1_205 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480 ec24948_5067_1_5 ec24948_5067_1_423 ec24948_5067_1_205 ec24948_5067_1_528

theorem ec24948_5067_1_680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_678 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_678 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_20 (ec24948_5067_1_678 g T)

theorem ec24948_5067_1_681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_674 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_674 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_20 (ec24948_5067_1_674 g T)

theorem ec24948_5067_1_682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_676 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_676 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5067_1_20 (ec24948_5067_1_676 g T)

theorem ec24948_5067_1_684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g) ec24948_5067_1_117 (ec24948_5067_1_464 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_543 g ec24948_5067_1_117 ec24948_5067_1_57 (ec24948_5067_1_464 g) (ec24948_5067_1_542 g)

theorem ec24948_5067_1_685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) (ec24948_5067_1_621 g T)) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) (ec24948_5067_1_625 g T)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) (ec24948_5067_1_621 g T))) (nat_lit 0) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_37 (ec24948_5067_1_625 g T) (ec24948_5067_1_621 g T)

theorem ec24948_5067_1_686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g) ec24948_5067_1_68 (ec24948_5067_1_429 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_550 g ec24948_5067_1_68 (ec24948_5067_1_329 g) (ec24948_5067_1_429 g) (ec24948_5067_1_553 g)

theorem ec24948_5067_1_689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_519 T) (ec24948_5067_1_491 g)) (ec24948_5067_1_625 g T) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec24948_5067_1_519 T)) (ec24948_5067_1_491 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec24948_5067_1_625 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_29 (ec24948_5067_1_519 T) (ec24948_5067_1_491 g) (ec24948_5067_1_625 g T)

theorem ec24948_5067_1_690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) ec24948_5067_1_243) (ec24948_5067_1_625 g T) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_625 g T) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_5067_1_243)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec24948_5067_1_625 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_632 g T ec24948_5067_1_243 (ec24948_5067_1_625 g T)

theorem ec24948_5067_1_697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g) ec24948_5067_1_84 (ec24948_5067_1_477 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_605 g ec24948_5067_1_84 (ec24948_5067_1_349 g) (ec24948_5067_1_477 g) (ec24948_5067_1_607 g)

theorem ec24948_5067_1_698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g) ec24948_5067_1_65 (ec24948_5067_1_465 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_616 g ec24948_5067_1_65 (ec24948_5067_1_416 g) (ec24948_5067_1_465 g) (ec24948_5067_1_614 g)

theorem ec24948_5067_1_703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g) ec24948_5067_1_79 (ec24948_5067_1_417 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_543 g ec24948_5067_1_79 (ec24948_5067_1_60 g) (ec24948_5067_1_417 g) (ec24948_5067_1_684 g)

theorem ec24948_5067_1_704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) (ec24948_5067_1_491 g))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) (ec24948_5067_1_482 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_333 T (ec24948_5067_1_491 g) (ec24948_5067_1_482 g) (@ec24948_5067_1_323 g ec24948_5067_1_243 ec24948_5067_1_180 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec24948_5067_1_342 ec24948_5067_1_243) (Int.negOfNat (nat_lit 1)) ec24948_5067_1_97 (@ec24948_5067_1_376 ec24948_5067_1_243 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec24948_5067_1_350 ec24948_5067_1_412 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))))

theorem ec24948_5067_1_705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_510 g a) ec24948_5067_1_234) (ec24948_5067_1_572 g)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_510 g a) (ec24948_5067_1_572 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @ec24948_5067_1_300 (ec24948_5067_1_572 g) (ec24948_5067_1_572 g) (ec24948_5067_1_510 g a) (ec24948_5067_1_24 (ec24948_5067_1_572 g))

theorem ec24948_5067_1_706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g) ec24948_5067_1_14 ec24948_5067_1_193 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_550 g ec24948_5067_1_14 (ec24948_5067_1_349 g) ec24948_5067_1_193 (ec24948_5067_1_686 g)

theorem ec24948_5067_1_708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) (ec24948_5067_1_491 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) (ec24948_5067_1_482 g))) (nat_lit 0) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_37 (ec24948_5067_1_491 g) (ec24948_5067_1_482 g) (ec24948_5067_1_63 T) ec24948_5067_1_240 (@ec24948_5067_1_37 ec24948_5067_1_243 ec24948_5067_1_180 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240 (@ec24948_5067_1_134 (ec24948_5067_1_357 ec24948_5067_1_180) (nat_lit 0) (@ec24948_5067_1_344 ec24948_5067_1_243 ec24948_5067_1_180 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec24948_5067_1_311 ec24948_5067_1_412 (ec24948_5067_1_126 (Int.negOfNat (nat_lit 1))) ec24948_5067_1_55)))

theorem ec24948_5067_1_710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_709 g T a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_709 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_20 (ec24948_5067_1_709 g T a)

theorem ec24948_5067_1_711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_709 g T a)) (ec24948_5067_1_709 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_24 (ec24948_5067_1_709 g T a)

theorem ec24948_5067_1_712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) ec24948_5067_1_243) (ec24948_5067_1_491 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) (ec24948_5067_1_491 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_293 (ec24948_5067_1_491 g) (ec24948_5067_1_491 g) (ec24948_5067_1_63 T) ec24948_5067_1_240 (ec24948_5067_1_431 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240 ec24948_5067_1_653)

theorem ec24948_5067_1_713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) (ec24948_5067_1_491 g)) ec24948_5067_1_243) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) (ec24948_5067_1_491 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_524 g ec24948_5067_1_243 (ec24948_5067_1_491 g) (ec24948_5067_1_63 T) ec24948_5067_1_240 (@ec24948_5067_1_293 ec24948_5067_1_243 ec24948_5067_1_243 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240 ec24948_5067_1_653)

theorem ec24948_5067_1_718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g) ec24948_5067_1_2 ec24948_5067_1_204 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_605 g ec24948_5067_1_2 (ec24948_5067_1_416 g) ec24948_5067_1_204 (ec24948_5067_1_697 g)

theorem ec24948_5067_1_719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g) ec24948_5067_1_22 ec24948_5067_1_203 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_543 g ec24948_5067_1_22 (ec24948_5067_1_329 g) ec24948_5067_1_203 (ec24948_5067_1_703 g)

theorem ec24948_5067_1_720 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g) ec24948_5067_1_0 ec24948_5067_1_222 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_616 g ec24948_5067_1_0 (ec24948_5067_1_390 g) ec24948_5067_1_222 (ec24948_5067_1_698 g)

theorem ec24948_5067_1_725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5067_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_100 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_606 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2415872)) (ec24948_5067_1_718 g)

theorem ec24948_5067_1_726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5067_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_151 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_544 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9780)) (ec24948_5067_1_719 g)

theorem ec24948_5067_1_727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_234 (ec24948_5067_1_709 g T a)) (ec24948_5067_1_709 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec24948_5067_1_234) (ec24948_5067_1_709 g T a)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec24948_5067_1_709 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec24948_5067_1_300 (ec24948_5067_1_709 g T a) (ec24948_5067_1_709 g T a)

theorem ec24948_5067_1_728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_661 g T a) ec24948_5067_1_234) (ec24948_5067_1_674 g T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_661 g T a) (ec24948_5067_1_674 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec24948_5067_1_300 (ec24948_5067_1_674 g T) (ec24948_5067_1_674 g T) (ec24948_5067_1_661 g T a) (ec24948_5067_1_24 (ec24948_5067_1_674 g T))

theorem ec24948_5067_1_729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_491 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5067_1_41 (ec24948_5067_1_491 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240 ec24948_5067_1_283 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5067_1_491 g) (ec24948_5067_1_491 g)) (@Eq.{1} Real (ec24948_5067_1_491 g) (ec24948_5067_1_491 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5067_1_491 g) (ec24948_5067_1_491 g)) (@Eq.{1} Real (ec24948_5067_1_491 g) (ec24948_5067_1_491 g))) (ec24948_5067_1_374 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5067_1_491 g) (ec24948_5067_1_457 g _a)) ec24948_5067_1_441)) (@Eq.refl.{1} Real (ec24948_5067_1_491 g)))

theorem ec24948_5067_1_730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_492 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5067_1_41 (ec24948_5067_1_492 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 ec24948_5067_1_283 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5067_1_492 g) (ec24948_5067_1_492 g)) (@Eq.{1} Real (ec24948_5067_1_492 g) (ec24948_5067_1_492 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5067_1_492 g) (ec24948_5067_1_492 g)) (@Eq.{1} Real (ec24948_5067_1_492 g) (ec24948_5067_1_492 g))) (ec24948_5067_1_374 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5067_1_492 g) (ec24948_5067_1_454 g _a)) ec24948_5067_1_441)) (@Eq.refl.{1} Real (ec24948_5067_1_492 g)))

theorem ec24948_5067_1_731 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_500 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5067_1_41 (ec24948_5067_1_500 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5067_1_240 ec24948_5067_1_283 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5067_1_500 g) (ec24948_5067_1_500 g)) (@Eq.{1} Real (ec24948_5067_1_500 g) (ec24948_5067_1_500 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5067_1_500 g) (ec24948_5067_1_500 g)) (@Eq.{1} Real (ec24948_5067_1_500 g) (ec24948_5067_1_500 g))) (ec24948_5067_1_374 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5067_1_500 g) (ec24948_5067_1_456 g _a)) ec24948_5067_1_441)) (@Eq.refl.{1} Real (ec24948_5067_1_500 g)))

theorem ec24948_5067_1_732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real (ec24948_5067_1_38 g a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_510 g a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @ec24948_5067_1_41 (ec24948_5067_1_510 g a) (ec24948_5067_1_38 g a) ec24948_5067_1_240 ec24948_5067_1_283 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5067_1_510 g a) (ec24948_5067_1_510 g a)) (@Eq.{1} Real (ec24948_5067_1_510 g a) (ec24948_5067_1_510 g a)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5067_1_510 g a) (ec24948_5067_1_510 g a)) (@Eq.{1} Real (ec24948_5067_1_510 g a) (ec24948_5067_1_510 g a))) (ec24948_5067_1_374 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5067_1_510 g a) (ec24948_5067_1_459 g a _a)) ec24948_5067_1_441)) (@Eq.refl.{1} Real (ec24948_5067_1_510 g a)))

theorem ec24948_5067_1_734 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5067_1_423 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec24948_5067_1_70 ec24948_5067_1_480 (Nat.add ec24948_5067_1_233 ec24948_5067_1_331) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5067_1_423 (nat_lit 0) (ec24948_5067_1_93 ec24948_5067_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec24948_5067_1_526) (ec24948_5067_1_527 ec24948_5067_1_5 ec24948_5067_1_423 ec24948_5067_1_205 ec24948_5067_1_528) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_5067_1_526 ec24948_5067_1_233 ec24948_5067_1_331 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_5067_1_526 ec24948_5067_1_148 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_5067_1_526 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5067_1_88 (nat_lit 0) ec24948_5067_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec24948_5067_1_526) (ec24948_5067_1_525 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec24948_5067_1_675) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_5067_1_526 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_5067_1_88) ec24948_5067_1_423 ec24948_5067_1_176 ec24948_5067_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_5067_1_526 ec24948_5067_1_88 ec24948_5067_1_106 (nat_lit 10000000000) (ec24948_5067_1_527 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec24948_5067_1_675)) (ec24948_5067_1_525 ec24948_5067_1_5 ec24948_5067_1_423 ec24948_5067_1_205 ec24948_5067_1_528) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24948_5067_1_423 ec24948_5067_1_88 Bool.false (nat_lit 10000000000) (nat_lit 0) ec24948_5067_1_385)))

theorem ec24948_5067_1_735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5067_1_423 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_734 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec24948_5067_1_737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_63 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5067_1_645 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5067_1_11 (ec24948_5067_1_63 T) (ec24948_5067_1_589 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5067_1_571 g) (ec24948_5067_1_645 g T) (ec24948_5067_1_733 T) (ec24948_5067_1_729 g) (@ec24948_5067_1_33 (ec24948_5067_1_519 T) ec24948_5067_1_234 (ec24948_5067_1_571 g) (ec24948_5067_1_645 g T) ec24948_5067_1_234 (ec24948_5067_1_645 g T) (@ec24948_5067_1_21 (ec24948_5067_1_519 T) (ec24948_5067_1_491 g) ec24948_5067_1_234 (ec24948_5067_1_625 g T) ec24948_5067_1_234 (ec24948_5067_1_645 g T) (ec24948_5067_1_712 g T) (ec24948_5067_1_10 (ec24948_5067_1_519 T)) (ec24948_5067_1_649 g T)) (ec24948_5067_1_594 g) (ec24948_5067_1_649 g T))

theorem ec24948_5067_1_738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_5067_1_442 g T a) (ec24948_5067_1_709 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_676 g T) (ec24948_5067_1_709 g T a)) (ec24948_5067_1_722 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_532 g T) (ec24948_5067_1_442 g T a)) (ec24948_5067_1_722 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec24948_5067_1_16 (ec24948_5067_1_532 g T) (ec24948_5067_1_676 g T) (ec24948_5067_1_442 g T a) (ec24948_5067_1_709 g T a) (ec24948_5067_1_722 g T a) (@ec24948_5067_1_11 (ec24948_5067_1_388 T) (ec24948_5067_1_588 T) (ec24948_5067_1_365 g) (ec24948_5067_1_642 g) (ec24948_5067_1_676 g T) (@ec24948_5067_1_11 ec24948_5067_1_332 (ec24948_5067_1_269 ec24948_5067_1_232 ec24948_5067_1_234) (ec24948_5067_1_63 T) (ec24948_5067_1_589 T) (ec24948_5067_1_588 T) (@ec24948_5067_1_30 ec24948_5067_1_332 (nat_lit 3) (@ec24948_5067_1_115 ec24948_5067_1_332 (nat_lit 3) (@Eq.refl.{1} Real (ec24948_5067_1_1 (ec24948_5067_1_7 ec24948_5067_1_111 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 1))))))) (ec24948_5067_1_733 T) (@ec24948_5067_1_33 ec24948_5067_1_232 ec24948_5067_1_234 (ec24948_5067_1_589 T) (ec24948_5067_1_588 T) ec24948_5067_1_234 (ec24948_5067_1_588 T) (@ec24948_5067_1_21 ec24948_5067_1_232 (ec24948_5067_1_519 T) ec24948_5067_1_234 (ec24948_5067_1_516 T) ec24948_5067_1_234 (ec24948_5067_1_588 T) (@ec24948_5067_1_303 ec24948_5067_1_243 ec24948_5067_1_232 (ec24948_5067_1_63 T) ec24948_5067_1_240 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5067_1_363 ec24948_5067_1_243) (nat_lit 3) ec24948_5067_1_154 (@ec24948_5067_1_389 ec24948_5067_1_243 (nat_lit 3) (nat_lit 1) (nat_lit 3) ec24948_5067_1_322 ec24948_5067_1_236 ec24948_5067_1_241 (@Eq.refl.{1} Nat (nat_lit 3))))) (ec24948_5067_1_10 ec24948_5067_1_232) (ec24948_5067_1_601 T)) (ec24948_5067_1_598 T) (ec24948_5067_1_601 T))) (@ec24948_5067_1_11 (ec24948_5067_1_309 g) (ec24948_5067_1_574 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5067_1_571 g) (ec24948_5067_1_642 g) (@ec24948_5067_1_11 ec24948_5067_1_121 (ec24948_5067_1_269 ec24948_5067_1_235 ec24948_5067_1_234) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_5067_1_573 g) (ec24948_5067_1_574 g) (@ec24948_5067_1_30 ec24948_5067_1_121 (nat_lit 4) (@ec24948_5067_1_115 ec24948_5067_1_121 (nat_lit 4) (@Eq.refl.{1} Real (ec24948_5067_1_42 (ec24948_5067_1_6 ec24948_5067_1_111 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 2))))))) (ec24948_5067_1_730 g) (@ec24948_5067_1_33 ec24948_5067_1_235 ec24948_5067_1_234 (ec24948_5067_1_573 g) (ec24948_5067_1_574 g) ec24948_5067_1_234 (ec24948_5067_1_574 g) (@ec24948_5067_1_21 ec24948_5067_1_235 (ec24948_5067_1_492 g) ec24948_5067_1_234 (ec24948_5067_1_484 g) ec24948_5067_1_234 (ec24948_5067_1_574 g) (ec24948_5067_1_433 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 ec24948_5067_1_652) (ec24948_5067_1_10 ec24948_5067_1_235) (ec24948_5067_1_592 g)) (ec24948_5067_1_591 g) (ec24948_5067_1_592 g))) (ec24948_5067_1_729 g) (@ec24948_5067_1_33 (ec24948_5067_1_484 g) ec24948_5067_1_234 (ec24948_5067_1_571 g) (ec24948_5067_1_642 g) ec24948_5067_1_234 (ec24948_5067_1_642 g) (@ec24948_5067_1_21 (ec24948_5067_1_484 g) (ec24948_5067_1_491 g) ec24948_5067_1_234 (ec24948_5067_1_622 g) ec24948_5067_1_234 (ec24948_5067_1_642 g) (@ec24948_5067_1_29 ec24948_5067_1_235 (ec24948_5067_1_491 g) (ec24948_5067_1_498 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (ec24948_5067_1_433 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240 ec24948_5067_1_652)) (ec24948_5067_1_10 (ec24948_5067_1_484 g)) (ec24948_5067_1_647 g)) (ec24948_5067_1_594 g) (ec24948_5067_1_647 g))) (@ec24948_5067_1_33 (ec24948_5067_1_516 T) ec24948_5067_1_234 (ec24948_5067_1_642 g) (ec24948_5067_1_676 g T) ec24948_5067_1_234 (ec24948_5067_1_676 g T) (@ec24948_5067_1_21 (ec24948_5067_1_516 T) (ec24948_5067_1_622 g) ec24948_5067_1_234 (ec24948_5067_1_657 g T) ec24948_5067_1_234 (ec24948_5067_1_676 g T) (@ec24948_5067_1_4 (ec24948_5067_1_516 T) (ec24948_5067_1_498 g) (ec24948_5067_1_626 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (@ec24948_5067_1_29 ec24948_5067_1_232 (ec24948_5067_1_498 g) (ec24948_5067_1_494 g) (ec24948_5067_1_63 T) ec24948_5067_1_240 (@ec24948_5067_1_303 ec24948_5067_1_235 ec24948_5067_1_245 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5067_1_363 ec24948_5067_1_235) (nat_lit 12) ec24948_5067_1_154 (@ec24948_5067_1_389 ec24948_5067_1_235 (nat_lit 3) (nat_lit 4) (nat_lit 12) ec24948_5067_1_322 ec24948_5067_1_236 ec24948_5067_1_246 ec24948_5067_1_49))))) (ec24948_5067_1_10 (ec24948_5067_1_516 T)) (ec24948_5067_1_682 g T)) (ec24948_5067_1_18 (ec24948_5067_1_642 g)) (ec24948_5067_1_682 g T)))

theorem ec24948_5067_1_740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_318 g T) (ec24948_5067_1_237 g a)) (ec24948_5067_1_709 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec24948_5067_1_662 g T (ec24948_5067_1_237 g a) (ec24948_5067_1_664 g a) (ec24948_5067_1_709 g T a) (ec24948_5067_1_737 g T) (@ec24948_5067_1_16 (ec24948_5067_1_38 g a) (ec24948_5067_1_578 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec24948_5067_1_572 g) (ec24948_5067_1_664 g a) (ec24948_5067_1_732 g a) (ec24948_5067_1_731 g) (ec24948_5067_1_705 g a)) (@ec24948_5067_1_638 g T (ec24948_5067_1_664 g a) (ec24948_5067_1_709 g T a) ec24948_5067_1_234 (ec24948_5067_1_709 g T a) (@ec24948_5067_1_630 g T (ec24948_5067_1_510 g a) (ec24948_5067_1_572 g) (ec24948_5067_1_661 g T a) (ec24948_5067_1_674 g T) (ec24948_5067_1_709 g T a) (ec24948_5067_1_690 g T (ec24948_5067_1_38 g a) ec24948_5067_1_240 (ec24948_5067_1_713 g T)) (@ec24948_5067_1_630 g T (ec24948_5067_1_500 g) ec24948_5067_1_234 (ec24948_5067_1_660 g T) ec24948_5067_1_234 (ec24948_5067_1_674 g T) (ec24948_5067_1_690 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5067_1_240 (ec24948_5067_1_713 g T)) (ec24948_5067_1_631 g T) (ec24948_5067_1_681 g T)) (ec24948_5067_1_728 g T a)) (ec24948_5067_1_18 (ec24948_5067_1_664 g a)) (ec24948_5067_1_710 g T a))

theorem ec24948_5067_1_743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_346 g a) (ec24948_5067_1_63 T)) (ec24948_5067_1_714 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec24948_5067_1_11 (ec24948_5067_1_346 g a) (ec24948_5067_1_691 g a) (ec24948_5067_1_63 T) (ec24948_5067_1_589 T) (ec24948_5067_1_714 g T a) (@ec24948_5067_1_16 (ec24948_5067_1_244 g a) (ec24948_5067_1_663 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec24948_5067_1_572 g) (ec24948_5067_1_691 g a) (@ec24948_5067_1_597 g (ec24948_5067_1_38 g a) (ec24948_5067_1_578 g a) (ec24948_5067_1_663 g a) (ec24948_5067_1_730 g) (ec24948_5067_1_732 g a) (@ec24948_5067_1_300 (ec24948_5067_1_578 g a) (ec24948_5067_1_578 g a) (ec24948_5067_1_492 g) (ec24948_5067_1_24 (ec24948_5067_1_578 g a)))) (ec24948_5067_1_731 g) (@ec24948_5067_1_32 (ec24948_5067_1_578 g a) (ec24948_5067_1_572 g) (ec24948_5067_1_664 g a) (ec24948_5067_1_492 g) (ec24948_5067_1_705 g a))) (ec24948_5067_1_733 T) (@ec24948_5067_1_33 (ec24948_5067_1_492 g) (ec24948_5067_1_664 g a) (ec24948_5067_1_589 T) (ec24948_5067_1_644 g T) (ec24948_5067_1_695 g T a) (ec24948_5067_1_714 g T a) (@ec24948_5067_1_21 (ec24948_5067_1_492 g) (ec24948_5067_1_519 T) ec24948_5067_1_234 (ec24948_5067_1_623 g T) ec24948_5067_1_234 (ec24948_5067_1_644 g T) (ec24948_5067_1_650 T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (ec24948_5067_1_683 T)) (ec24948_5067_1_10 (ec24948_5067_1_492 g)) (ec24948_5067_1_20 (ec24948_5067_1_644 g T))) (@ec24948_5067_1_33 (ec24948_5067_1_510 g a) (ec24948_5067_1_572 g) (ec24948_5067_1_589 T) (ec24948_5067_1_646 g T a) (ec24948_5067_1_643 g T) (ec24948_5067_1_695 g T a) (@ec24948_5067_1_21 (ec24948_5067_1_510 g a) (ec24948_5067_1_519 T) ec24948_5067_1_234 (ec24948_5067_1_628 g T a) ec24948_5067_1_234 (ec24948_5067_1_646 g T a) (ec24948_5067_1_650 T (ec24948_5067_1_38 g a) ec24948_5067_1_240 (ec24948_5067_1_683 T)) (ec24948_5067_1_10 (ec24948_5067_1_510 g a)) (ec24948_5067_1_20 (ec24948_5067_1_646 g T a))) (@ec24948_5067_1_33 (ec24948_5067_1_500 g) ec24948_5067_1_234 (ec24948_5067_1_589 T) (ec24948_5067_1_643 g T) ec24948_5067_1_234 (ec24948_5067_1_643 g T) (@ec24948_5067_1_21 (ec24948_5067_1_500 g) (ec24948_5067_1_519 T) ec24948_5067_1_234 (ec24948_5067_1_624 g T) ec24948_5067_1_234 (ec24948_5067_1_643 g T) (ec24948_5067_1_650 T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5067_1_240 (ec24948_5067_1_683 T)) (ec24948_5067_1_10 (ec24948_5067_1_500 g)) (ec24948_5067_1_648 g T)) (ec24948_5067_1_598 T) (ec24948_5067_1_648 g T)) (@ec24948_5067_1_300 (ec24948_5067_1_643 g T) (ec24948_5067_1_643 g T) (ec24948_5067_1_628 g T a) (ec24948_5067_1_24 (ec24948_5067_1_643 g T)))) (@ec24948_5067_1_300 (ec24948_5067_1_695 g T a) (ec24948_5067_1_695 g T a) (ec24948_5067_1_623 g T) (ec24948_5067_1_24 (ec24948_5067_1_695 g T a))))

theorem ec24948_5067_1_746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5067_1_571 g) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_714 g T a) (ec24948_5067_1_571 g)) (ec24948_5067_1_721 g T a) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_403 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5067_1_721 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec24948_5067_1_11 (ec24948_5067_1_403 g T a) (ec24948_5067_1_714 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5067_1_571 g) (ec24948_5067_1_721 g T a) (ec24948_5067_1_743 g T a)

theorem ec24948_5067_1_747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_714 g T a) (ec24948_5067_1_571 g)) (ec24948_5067_1_721 g T a) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_403 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5067_1_721 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_746 g T a (ec24948_5067_1_729 g)

theorem ec24948_5067_1_755 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_676 g T) (ec24948_5067_1_709 g T a)) (ec24948_5067_1_722 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_532 g T) (ec24948_5067_1_442 g T a)) (ec24948_5067_1_722 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_738 g T a (ec24948_5067_1_740 g T a)

theorem ec24948_5067_1_756 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_532 g T) (ec24948_5067_1_442 g T a)) (ec24948_5067_1_722 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_755 g T a (ec24948_5067_1_727 g T a (ec24948_5067_1_657 g T) (ec24948_5067_1_711 g T a))

theorem ec24948_5067_1_757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_403 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5067_1_721 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_747 g T a (@ec24948_5067_1_33 (ec24948_5067_1_623 g T) (ec24948_5067_1_695 g T a) (ec24948_5067_1_571 g) (ec24948_5067_1_677 g T) (ec24948_5067_1_709 g T a) (ec24948_5067_1_721 g T a) (@ec24948_5067_1_21 (ec24948_5067_1_623 g T) (ec24948_5067_1_491 g) ec24948_5067_1_234 (ec24948_5067_1_659 g T) ec24948_5067_1_234 (ec24948_5067_1_677 g T) (ec24948_5067_1_689 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (ec24948_5067_1_712 g T)) (ec24948_5067_1_10 (ec24948_5067_1_623 g T)) (ec24948_5067_1_20 (ec24948_5067_1_677 g T))) (@ec24948_5067_1_33 (ec24948_5067_1_628 g T a) (ec24948_5067_1_643 g T) (ec24948_5067_1_571 g) (ec24948_5067_1_679 g T a) (ec24948_5067_1_674 g T) (ec24948_5067_1_709 g T a) (@ec24948_5067_1_21 (ec24948_5067_1_628 g T a) (ec24948_5067_1_491 g) ec24948_5067_1_234 (ec24948_5067_1_661 g T a) ec24948_5067_1_234 (ec24948_5067_1_679 g T a) (ec24948_5067_1_689 g T (ec24948_5067_1_38 g a) ec24948_5067_1_240 (ec24948_5067_1_712 g T)) (ec24948_5067_1_10 (ec24948_5067_1_628 g T a)) (ec24948_5067_1_20 (ec24948_5067_1_679 g T a))) (@ec24948_5067_1_33 (ec24948_5067_1_624 g T) ec24948_5067_1_234 (ec24948_5067_1_571 g) (ec24948_5067_1_674 g T) ec24948_5067_1_234 (ec24948_5067_1_674 g T) (@ec24948_5067_1_21 (ec24948_5067_1_624 g T) (ec24948_5067_1_491 g) ec24948_5067_1_234 (ec24948_5067_1_660 g T) ec24948_5067_1_234 (ec24948_5067_1_674 g T) (ec24948_5067_1_689 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5067_1_240 (ec24948_5067_1_712 g T)) (ec24948_5067_1_10 (ec24948_5067_1_624 g T)) (ec24948_5067_1_681 g T)) (ec24948_5067_1_594 g) (ec24948_5067_1_681 g T)) (ec24948_5067_1_728 g T a)) (ec24948_5067_1_727 g T a (ec24948_5067_1_659 g T) (ec24948_5067_1_711 g T a)))

theorem ec24948_5067_1_759 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_5067_1_534 g T) (ec24948_5067_1_678 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_721 g T a) (ec24948_5067_1_678 g T)) (ec24948_5067_1_722 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_452 g T a) (ec24948_5067_1_534 g T)) (ec24948_5067_1_722 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec24948_5067_1_16 (ec24948_5067_1_452 g T a) (ec24948_5067_1_721 g T a) (ec24948_5067_1_534 g T) (ec24948_5067_1_678 g T) (ec24948_5067_1_722 g T a) (ec24948_5067_1_757 g T a)

theorem ec24948_5067_1_772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_721 g T a) (ec24948_5067_1_678 g T)) (ec24948_5067_1_722 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_452 g T a) (ec24948_5067_1_534 g T)) (ec24948_5067_1_722 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_759 g T a (@ec24948_5067_1_662 g T (ec24948_5067_1_426 g) (ec24948_5067_1_575 g) (ec24948_5067_1_678 g T) (ec24948_5067_1_737 g T) (@ec24948_5067_1_597 g (ec24948_5067_1_381 g) (ec24948_5067_1_576 g) (ec24948_5067_1_575 g) (ec24948_5067_1_730 g) (@ec24948_5067_1_11 ec24948_5067_1_328 (ec24948_5067_1_269 ec24948_5067_1_247 ec24948_5067_1_234) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_5067_1_573 g) (ec24948_5067_1_576 g) (@ec24948_5067_1_30 ec24948_5067_1_328 (nat_lit 10) (@ec24948_5067_1_115 ec24948_5067_1_328 (nat_lit 10) (@Eq.refl.{1} Real (ec24948_5067_1_27 (ec24948_5067_1_48 ec24948_5067_1_111 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8))))))) (ec24948_5067_1_730 g) (@ec24948_5067_1_33 ec24948_5067_1_247 ec24948_5067_1_234 (ec24948_5067_1_573 g) (ec24948_5067_1_576 g) ec24948_5067_1_234 (ec24948_5067_1_576 g) (@ec24948_5067_1_21 ec24948_5067_1_247 (ec24948_5067_1_492 g) ec24948_5067_1_234 (ec24948_5067_1_495 g) ec24948_5067_1_234 (ec24948_5067_1_576 g) (@ec24948_5067_1_4 ec24948_5067_1_247 ec24948_5067_1_243 ec24948_5067_1_247 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5067_1_256 ec24948_5067_1_247 ec24948_5067_1_243) (nat_lit 10) ec24948_5067_1_154 (@ec24948_5067_1_326 ec24948_5067_1_247 ec24948_5067_1_243 (nat_lit 10) (nat_lit 1) (nat_lit 10) ec24948_5067_1_322 ec24948_5067_1_231 ec24948_5067_1_241 (@Eq.refl.{1} Nat (nat_lit 10))))) (ec24948_5067_1_10 ec24948_5067_1_247) (ec24948_5067_1_593 g)) (ec24948_5067_1_591 g) (ec24948_5067_1_593 g))) (@ec24948_5067_1_23 (ec24948_5067_1_492 g) ec24948_5067_1_234 (ec24948_5067_1_495 g) ec24948_5067_1_234 (ec24948_5067_1_486 g) ec24948_5067_1_234 (@ec24948_5067_1_286 ec24948_5067_1_247 ec24948_5067_1_239 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5067_1_357 ec24948_5067_1_247) (nat_lit 11) ec24948_5067_1_154 (@ec24948_5067_1_422 ec24948_5067_1_247 (nat_lit 1) (nat_lit 10) (nat_lit 11) ec24948_5067_1_311 ec24948_5067_1_241 ec24948_5067_1_231 ec24948_5067_1_26))) ec24948_5067_1_305)) (@ec24948_5067_1_638 g T (ec24948_5067_1_575 g) (ec24948_5067_1_678 g T) ec24948_5067_1_234 (ec24948_5067_1_678 g T) (@ec24948_5067_1_630 g T (ec24948_5067_1_486 g) ec24948_5067_1_234 (ec24948_5067_1_658 g T) ec24948_5067_1_234 (ec24948_5067_1_678 g T) (@ec24948_5067_1_632 g T ec24948_5067_1_239 (ec24948_5067_1_627 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (@ec24948_5067_1_524 g ec24948_5067_1_239 (ec24948_5067_1_499 g) (ec24948_5067_1_63 T) ec24948_5067_1_240 (@ec24948_5067_1_293 ec24948_5067_1_239 ec24948_5067_1_239 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5067_1_364 ec24948_5067_1_239) (nat_lit 11) ec24948_5067_1_154 (@ec24948_5067_1_393 ec24948_5067_1_239 (nat_lit 1) (nat_lit 11) (nat_lit 11) ec24948_5067_1_322 ec24948_5067_1_241 ec24948_5067_1_248 ec24948_5067_1_26))))) (ec24948_5067_1_631 g T) (ec24948_5067_1_680 g T)) (ec24948_5067_1_18 (ec24948_5067_1_575 g)) (ec24948_5067_1_680 g T)))

theorem ec24948_5067_1_773 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_452 g T a) (ec24948_5067_1_534 g T)) (ec24948_5067_1_722 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_772 g T a (@ec24948_5067_1_23 (ec24948_5067_1_659 g T) (ec24948_5067_1_709 g T a) (ec24948_5067_1_658 g T) ec24948_5067_1_234 (ec24948_5067_1_657 g T) (ec24948_5067_1_709 g T a) (@ec24948_5067_1_19 (ec24948_5067_1_625 g T) (ec24948_5067_1_627 g T) (ec24948_5067_1_626 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (@ec24948_5067_1_19 (ec24948_5067_1_491 g) (ec24948_5067_1_499 g) (ec24948_5067_1_494 g) (ec24948_5067_1_63 T) ec24948_5067_1_240 (@ec24948_5067_1_286 ec24948_5067_1_239 ec24948_5067_1_245 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5067_1_357 ec24948_5067_1_239) (nat_lit 12) ec24948_5067_1_154 (@ec24948_5067_1_422 ec24948_5067_1_239 (nat_lit 1) (nat_lit 11) (nat_lit 12) ec24948_5067_1_311 ec24948_5067_1_241 ec24948_5067_1_248 ec24948_5067_1_49))))) (ec24948_5067_1_710 g T a))

theorem ec24948_5067_1_774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_5067_1_639 g T a) (ec24948_5067_1_722 g T a) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5067_1_722 g T a) (ec24948_5067_1_722 g T a)) ec24948_5067_1_234 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5067_1_640 g T a) (ec24948_5067_1_639 g T a)) ec24948_5067_1_234 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing (ec24948_5067_1_640 g T a) (ec24948_5067_1_722 g T a) (ec24948_5067_1_639 g T a) (ec24948_5067_1_722 g T a) ec24948_5067_1_234 (ec24948_5067_1_773 g T a)

theorem ec24948_5067_1_775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5067_1_722 g T a) (ec24948_5067_1_722 g T a)) ec24948_5067_1_234 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5067_1_640 g T a) (ec24948_5067_1_639 g T a)) ec24948_5067_1_234 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_774 g T a (ec24948_5067_1_756 g T a)

theorem ec24948_5067_1_776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5067_1_640 g T a) (ec24948_5067_1_639 g T a)) ec24948_5067_1_234 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_775 g T a (@Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing (ec24948_5067_1_722 g T a) (ec24948_5067_1_722 g T a) (ec24948_5067_1_269 (ec24948_5067_1_655 g T) (ec24948_5067_1_707 g T a)) ec24948_5067_1_234 (@ec24948_5067_1_46 (ec24948_5067_1_657 g T) (ec24948_5067_1_709 g T a) (ec24948_5067_1_655 g T) (ec24948_5067_1_707 g T a) (@ec24948_5067_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (ec24948_5067_1_626 g T) (ec24948_5067_1_618 g T) (@ec24948_5067_1_333 T (ec24948_5067_1_494 g) (ec24948_5067_1_481 g) (@ec24948_5067_1_323 g ec24948_5067_1_245 ec24948_5067_1_186 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec24948_5067_1_342 ec24948_5067_1_245) (Int.negOfNat (nat_lit 12)) ec24948_5067_1_97 (@ec24948_5067_1_376 ec24948_5067_1_245 (Int.ofNat (nat_lit 12)) (Int.negOfNat (nat_lit 12)) ec24948_5067_1_350 ec24948_5067_1_409 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 12)))))))) (@ec24948_5067_1_46 (ec24948_5067_1_661 g T a) (ec24948_5067_1_674 g T) (ec24948_5067_1_656 g T a) (ec24948_5067_1_671 g T) (@ec24948_5067_1_31 (ec24948_5067_1_38 g a) ec24948_5067_1_240 (ec24948_5067_1_625 g T) (ec24948_5067_1_621 g T) (ec24948_5067_1_704 g T)) (@ec24948_5067_1_46 (ec24948_5067_1_660 g T) ec24948_5067_1_234 (ec24948_5067_1_654 g T) ec24948_5067_1_234 (@ec24948_5067_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5067_1_240 (ec24948_5067_1_625 g T) (ec24948_5067_1_621 g T) (ec24948_5067_1_704 g T)) (@Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing)))) (@ec24948_5067_1_9 (ec24948_5067_1_657 g T) (ec24948_5067_1_709 g T a) (ec24948_5067_1_655 g T) (ec24948_5067_1_707 g T a) ec24948_5067_1_234 (@ec24948_5067_1_37 (ec24948_5067_1_626 g T) (ec24948_5067_1_618 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_240 (@ec24948_5067_1_37 (ec24948_5067_1_494 g) (ec24948_5067_1_481 g) (ec24948_5067_1_63 T) ec24948_5067_1_240 (@ec24948_5067_1_37 ec24948_5067_1_245 ec24948_5067_1_186 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_240 (@ec24948_5067_1_134 (ec24948_5067_1_269 ec24948_5067_1_245 ec24948_5067_1_186) (nat_lit 0) (@ec24948_5067_1_344 ec24948_5067_1_245 ec24948_5067_1_186 (Int.ofNat (nat_lit 12)) (Int.negOfNat (nat_lit 12)) (Int.ofNat (nat_lit 0)) ec24948_5067_1_311 ec24948_5067_1_409 (ec24948_5067_1_126 (Int.negOfNat (nat_lit 12))) ec24948_5067_1_55))))) (@ec24948_5067_1_9 (ec24948_5067_1_661 g T a) (ec24948_5067_1_674 g T) (ec24948_5067_1_656 g T a) (ec24948_5067_1_671 g T) ec24948_5067_1_234 (ec24948_5067_1_685 g T (ec24948_5067_1_38 g a) ec24948_5067_1_240 (ec24948_5067_1_708 g T)) (@ec24948_5067_1_9 (ec24948_5067_1_660 g T) ec24948_5067_1_234 (ec24948_5067_1_654 g T) ec24948_5067_1_234 ec24948_5067_1_234 (ec24948_5067_1_685 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5067_1_240 (ec24948_5067_1_708 g T)) ec24948_5067_1_305))))

theorem ec24948_5067_1_777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_5067_1_43) ec24948_5067_1_234 ec24948_5067_1_234 → @Eq.{1} Real ec24948_5067_1_307 ec24948_5067_1_234 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_5067_1_43) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec24948_5067_1_640 g T a) (ec24948_5067_1_639 g T a)) ec24948_5067_1_307 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @Mathlib.Tactic.Ring.le_congr.{0} Real (@Preorder.toLE.{0} Real ec24948_5067_1_43) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec24948_5067_1_640 g T a) (ec24948_5067_1_639 g T a)) ec24948_5067_1_234 ec24948_5067_1_234 ec24948_5067_1_307 (ec24948_5067_1_776 g T a)

theorem ec24948_5067_1_778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec24948_5067_1_307 ec24948_5067_1_234 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_5067_1_43) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec24948_5067_1_640 g T a) (ec24948_5067_1_639 g T a)) ec24948_5067_1_307 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_777 g T a (@le_refl.{0} Real ec24948_5067_1_43 ec24948_5067_1_234)

theorem ec24948_5067_1_779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_5067_1_43) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec24948_5067_1_640 g T a) (ec24948_5067_1_639 g T a)) ec24948_5067_1_307 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_5067_1_778 g T a (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec24948_5067_1_307 (@ec24948_5067_1_115 ec24948_5067_1_307 (nat_lit 0) (@Nat.cast_zero.{0} Real ec24948_5067_1_75)))

theorem ec24948_5067_1_780 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec24948_5067_1_640 g T a) (ec24948_5067_1_639 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @Mathlib.Tactic.LinearCombination.le_rearrange.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid (ec24948_5067_1_640 g T a) (ec24948_5067_1_639 g T a) (ec24948_5067_1_779 g T a)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


