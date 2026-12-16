-- Prove2me | Definitions.hex_ab.hex_f2.Def_OAIQ844VE381
-- name    : OAIQ844VE381
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:30:48.448355+00:00
-- url     : https://prove2.me/theorems/abf2e18f-d3a3-5512-889d-50e00ecacbc4
-- title:
--   Definitions bundle OAIQ844VE381 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 209 declarations of OpenAI's Lean: 209 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE371` and `OAIQ844VE372` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE391`.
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
import Definitions.hex_18.hex_b3.Def_OAIQ844VE371
import Definitions.hex_1a.hex_5b.Def_OAIQ844VE372

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

theorem ec24948_5651_1_1148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)

theorem ec24948_5651_1_1150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)

theorem ec24948_5651_1_1152 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)

theorem ec24948_5651_1_1153 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5651_1_1149 g T)

theorem ec24948_5651_1_1154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_5651_1_1149 g T)

theorem ec24948_5651_1_1155 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_5651_1_1149 g T)

theorem ec24948_5651_1_1156 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_5651_1_1149 g T)

theorem ec24948_5651_1_1157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5651_1_1149 g T)

theorem ec24948_5651_1_1158 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5651_1_1149 g T)

theorem ec24948_5651_1_1159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5651_1_1149 g T)

theorem ec24948_5651_1_1160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_5651_1_1149 g T)

theorem ec24948_5651_1_1161 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5651_1_1149 g T)

theorem ec24948_5651_1_1163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) ec24948_5651_1_251 (ec24948_5651_1_1021 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1060 g T ec24948_5651_1_251 (ec24948_5651_1_809 g T) (ec24948_5651_1_1021 g T) (ec24948_5651_1_1067 g T)

theorem ec24948_5651_1_1165 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_77) ec24948_5651_1_726 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_5651_1_77)) (Nat.mul n ec24948_5651_1_726) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1157 g T ec24948_5651_1_77 ec24948_5651_1_726

theorem ec24948_5651_1_1175 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_535 g T) (ec24948_5651_1_405 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec24948_5651_1_215 g) (ec24948_5651_1_442 g T) (ec24948_5651_1_165 g T) (ec24948_5651_1_535 g T) (ec24948_5651_1_405 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec24948_5651_1_313 g (ec24948_5651_1_442 g T)) (ec24948_5651_1_535 g T) (ec24948_5651_1_617 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24948_5651_1_215 g) (ec24948_5651_1_442 g T) (ec24948_5651_1_381 g) (ec24948_5651_1_512 g T) (ec24948_5651_1_617 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5651_1_285 g) (ec24948_5651_1_273 g) (ec24948_5651_1_381 g) (ec24948_5651_1_0 g) (ec24948_5651_1_51 g) (ec24948_5651_1_14 g ec24948_5651_1_131 (ec24948_5651_1_273 g) (ec24948_5651_1_273 g) (ec24948_5651_1_290 g))) (ec24948_5651_1_451 g T) (ec24948_5651_1_14 g (ec24948_5651_1_273 g) (ec24948_5651_1_512 g T) (ec24948_5651_1_551 g T) (ec24948_5651_1_181 g (ec24948_5651_1_512 g T) (ec24948_5651_1_512 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec24948_5651_1_512 g T))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24948_5651_1_485 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5651_1_549 g T) (ec24948_5651_1_273 g) (ec24948_5651_1_617 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24948_5651_1_442 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (ec24948_5651_1_512 g T) (ec24948_5651_1_285 g) (ec24948_5651_1_549 g T) (ec24948_5651_1_451 g T) (ec24948_5651_1_0 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (ec24948_5651_1_512 g T) ec24948_5651_1_131 (ec24948_5651_1_512 g T) (ec24948_5651_1_514 g T))) (ec24948_5651_1_51 g) (ec24948_5651_1_14 g (ec24948_5651_1_512 g T) (ec24948_5651_1_273 g) (ec24948_5651_1_551 g T) (ec24948_5651_1_15 g (ec24948_5651_1_512 g T) ec24948_5651_1_131 (ec24948_5651_1_512 g T) (ec24948_5651_1_514 g T))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec24948_5651_1_215 g) (nat_lit 3) (ec24948_5651_1_129 g T) (ec24948_5651_1_383 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec24948_5651_1_383 g T))) (ec24948_5651_1_665 g T)

theorem ec24948_5651_1_1182 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) ec24948_5651_1_214 (ec24948_5651_1_997 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1060 g T ec24948_5651_1_214 (ec24948_5651_1_548 g T) (ec24948_5651_1_997 g T) (ec24948_5651_1_1163 g T)

theorem ec24948_5651_1_1187 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_498 (ec24948_5651_1_1114 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_498 ec24948_5651_1_77 (ec24948_5651_1_1114 g T) (ec24948_5651_1_1121 g T)

theorem ec24948_5651_1_1188 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) ec24948_5651_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_498) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_498 ec24948_5651_1_77 (ec24948_5651_1_1114 g T) (ec24948_5651_1_1121 g T)

theorem ec24948_5651_1_1191 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) ec24948_5651_1_183 (ec24948_5651_1_953 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1060 g T ec24948_5651_1_183 (ec24948_5651_1_681 g T) (ec24948_5651_1_953 g T) (ec24948_5651_1_1182 g T)

theorem ec24948_5651_1_1197 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T)) (ec24948_5651_1_613 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_268 ec24948_5651_1_148) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1062 g T ec24948_5651_1_148 (ec24948_5651_1_613 g T) (ec24948_5651_1_827 g T) (ec24948_5651_1_1191 g T)

theorem ec24948_5651_1_1200 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) ec24948_5651_1_148 (ec24948_5651_1_827 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1060 g T ec24948_5651_1_148 (ec24948_5651_1_613 g T) (ec24948_5651_1_827 g T) (ec24948_5651_1_1191 g T)

theorem ec24948_5651_1_1204 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) ec24948_5651_1_92 (ec24948_5651_1_668 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1060 g T ec24948_5651_1_92 (ec24948_5651_1_535 g T) (ec24948_5651_1_668 g T) (ec24948_5651_1_1200 g T)

theorem ec24948_5651_1_1207 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_487 (ec24948_5651_1_1111 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_487 ec24948_5651_1_80 (ec24948_5651_1_1111 g T) (ec24948_5651_1_1187 g T)

theorem ec24948_5651_1_1210 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) ec24948_5651_1_37 (ec24948_5651_1_423 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1060 g T ec24948_5651_1_37 (ec24948_5651_1_484 g T) (ec24948_5651_1_423 g T) (ec24948_5651_1_1204 g T)

theorem ec24948_5651_1_1211 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_475 (ec24948_5651_1_1102 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_475 (ec24948_5651_1_103 g) (ec24948_5651_1_1102 g T) (ec24948_5651_1_1207 g T)

theorem ec24948_5651_1_1214 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_470 (ec24948_5651_1_1099 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_470 ec24948_5651_1_87 (ec24948_5651_1_1099 g T) (ec24948_5651_1_1211 g T)

theorem ec24948_5651_1_1215 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_452 (ec24948_5651_1_1097 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_452 ec24948_5651_1_85 (ec24948_5651_1_1097 g T) (ec24948_5651_1_1214 g T)

theorem ec24948_5651_1_1223 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) ec24948_5651_1_139 ec24948_5651_1_733 → @Eq.{1} Real ec24948_5651_1_85 ec24948_5651_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_697 ec24948_5651_1_733) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1127 g T ec24948_5651_1_85 ec24948_5651_1_139 ec24948_5651_1_697 ec24948_5651_1_733 (ec24948_5651_1_1120 g T ec24948_5651_1_452 ec24948_5651_1_85 (ec24948_5651_1_1097 g T) (ec24948_5651_1_1214 g T))

theorem ec24948_5651_1_1229 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_535 g T) (ec24948_5651_1_405 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_350 ec24948_5651_1_335) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1073 g T (ec24948_5651_1_535 g T) (ec24948_5651_1_405 g T) ec24948_5651_1_350 ec24948_5651_1_335 (ec24948_5651_1_1065 g T ec24948_5651_1_92 (ec24948_5651_1_535 g T) (ec24948_5651_1_668 g T) (ec24948_5651_1_1200 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5651_1_1068 g T) (ec24948_5651_1_383 g T) ec24948_5651_1_305 (nat_lit 3) (ec24948_5651_1_1062 g T (nat_lit 1) (ec24948_5651_1_383 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec24948_5651_1_1210 g T)))

theorem ec24948_5651_1_1231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) ec24948_5651_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_450) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_450 ec24948_5651_1_90 (ec24948_5651_1_1094 g T) (ec24948_5651_1_1215 g T)

theorem ec24948_5651_1_1232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_450) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_450 ec24948_5651_1_90 (ec24948_5651_1_1094 g T) (ec24948_5651_1_1215 g T)

theorem ec24948_5651_1_1233 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_450 (ec24948_5651_1_1094 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_450 ec24948_5651_1_90 (ec24948_5651_1_1094 g T) (ec24948_5651_1_1215 g T)

theorem ec24948_5651_1_1235 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_809 g T) (ec24948_5651_1_795 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_431 ec24948_5651_1_511) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1073 g T (ec24948_5651_1_809 g T) (ec24948_5651_1_795 g T) ec24948_5651_1_431 ec24948_5651_1_511 (ec24948_5651_1_1065 g T ec24948_5651_1_251 (ec24948_5651_1_809 g T) (ec24948_5651_1_1021 g T) (ec24948_5651_1_1067 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_5651_1_1068 g T) (ec24948_5651_1_535 g T) (ec24948_5651_1_613 g T) ec24948_5651_1_348 ec24948_5651_1_369 (ec24948_5651_1_1062 g T ec24948_5651_1_92 (ec24948_5651_1_535 g T) (ec24948_5651_1_668 g T) (ec24948_5651_1_1200 g T)) (ec24948_5651_1_1197 g T))

theorem ec24948_5651_1_1236 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_431 ec24948_5651_1_511) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1235 g T (ec24948_5651_1_798 g T)

theorem ec24948_5651_1_1239 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) ec24948_5651_1_566 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_673 ec24948_5651_1_566) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1079 g T ec24948_5651_1_673 ec24948_5651_1_566 Bool.false Bool.false (ec24948_5651_1_1236 g T)

theorem ec24948_5651_1_1242 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) ec24948_5651_1_472 ec24948_5651_1_657 → @Eq.{1} Real ec24948_5651_1_472 ec24948_5651_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_686 ec24948_5651_1_657) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T ec24948_5651_1_90 ec24948_5651_1_472 ec24948_5651_1_686 ec24948_5651_1_657 (ec24948_5651_1_1232 g T)

theorem ec24948_5651_1_1247 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_168 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_435) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_435 (ec24948_5651_1_168 g) (ec24948_5651_1_1088 g T) (ec24948_5651_1_1233 g T)

theorem ec24948_5651_1_1248 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_435 (ec24948_5651_1_1088 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_435 (ec24948_5651_1_168 g) (ec24948_5651_1_1088 g T) (ec24948_5651_1_1233 g T)

theorem ec24948_5651_1_1249 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_168 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_435) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_435 (ec24948_5651_1_168 g) (ec24948_5651_1_1088 g T) (ec24948_5651_1_1233 g T)

theorem ec24948_5651_1_1250 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24948_5651_1_124 ec24948_5651_1_87)) (Nat.add ec24948_5651_1_731 ec24948_5651_1_703) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1132 g T ec24948_5651_1_124 ec24948_5651_1_87 ec24948_5651_1_731 ec24948_5651_1_703 (ec24948_5651_1_1131 g T ec24948_5651_1_77 ec24948_5651_1_723 (nat_lit 10) (ec24948_5651_1_1120 g T ec24948_5651_1_498 ec24948_5651_1_77 (ec24948_5651_1_1114 g T) (ec24948_5651_1_1121 g T))) (ec24948_5651_1_1120 g T ec24948_5651_1_470 ec24948_5651_1_87 (ec24948_5651_1_1099 g T) (ec24948_5651_1_1211 g T))

theorem ec24948_5651_1_1251 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_350 ec24948_5651_1_335) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1229 g T (ec24948_5651_1_1175 g T)

theorem ec24948_5651_1_1254 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) ec24948_5651_1_533 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_486 ec24948_5651_1_533) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1079 g T ec24948_5651_1_486 ec24948_5651_1_533 Bool.false Bool.false (ec24948_5651_1_1251 g T)

theorem ec24948_5651_1_1256 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_134 g) ec24948_5651_1_713 → @Eq.{1} Real (ec24948_5651_1_168 g) (ec24948_5651_1_134 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_679 ec24948_5651_1_713) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1127 g T (ec24948_5651_1_168 g) (ec24948_5651_1_134 g) ec24948_5651_1_679 ec24948_5651_1_713 (ec24948_5651_1_1249 g T)

theorem ec24948_5651_1_1258 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) ec24948_5651_1_90 ec24948_5651_1_683 → @Eq.{1} Real ec24948_5651_1_90 ec24948_5651_1_218 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_915 ec24948_5651_1_683) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T ec24948_5651_1_218 ec24948_5651_1_90 ec24948_5651_1_915 ec24948_5651_1_683 (ec24948_5651_1_1250 g T)

theorem ec24948_5651_1_1260 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_79 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_422) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_422 (ec24948_5651_1_79 g) (ec24948_5651_1_1084 g T) (ec24948_5651_1_1248 g T)

theorem ec24948_5651_1_1261 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_422 (ec24948_5651_1_1084 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_422 (ec24948_5651_1_79 g) (ec24948_5651_1_1084 g T) (ec24948_5651_1_1248 g T)

theorem ec24948_5651_1_1262 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_79 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_422) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_422 (ec24948_5651_1_79 g) (ec24948_5651_1_1084 g T) (ec24948_5651_1_1248 g T)

theorem ec24948_5651_1_1263 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_85 ec24948_5651_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_697 ec24948_5651_1_733) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1223 g T (ec24948_5651_1_1126 g T ec24948_5651_1_77 ec24948_5651_1_725 (nat_lit 2) (ec24948_5651_1_1188 g T))

theorem ec24948_5651_1_1264 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_697 ec24948_5651_1_733) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1263 g T ec24948_5651_1_170

theorem ec24948_5651_1_1265 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_87 ec24948_5651_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_724 ec24948_5651_1_710) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T ec24948_5651_1_136 ec24948_5651_1_87 ec24948_5651_1_724 ec24948_5651_1_710 (ec24948_5651_1_1131 g T ec24948_5651_1_80 ec24948_5651_1_720 (nat_lit 10) (ec24948_5651_1_1120 g T ec24948_5651_1_487 ec24948_5651_1_80 (ec24948_5651_1_1111 g T) (ec24948_5651_1_1187 g T))) (ec24948_5651_1_1119 g T ec24948_5651_1_470 ec24948_5651_1_87 (ec24948_5651_1_1099 g T) (ec24948_5651_1_1211 g T))

theorem ec24948_5651_1_1266 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_724 ec24948_5651_1_710) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1265 g T ec24948_5651_1_167

theorem ec24948_5651_1_1273 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_913) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_913 Bool.false (nat_lit 127) (ec24948_5651_1_1264 g T)

theorem ec24948_5651_1_1276 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_914) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_914 Bool.false (nat_lit 127) (ec24948_5651_1_1266 g T)

theorem ec24948_5651_1_1277 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_361 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_414) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_414 (ec24948_5651_1_361 g) (ec24948_5651_1_1081 g T) (ec24948_5651_1_1261 g T)

theorem ec24948_5651_1_1278 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_361 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_414) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_414 (ec24948_5651_1_361 g) (ec24948_5651_1_1081 g T) (ec24948_5651_1_1261 g T)

theorem ec24948_5651_1_1279 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_414 (ec24948_5651_1_1081 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_414 (ec24948_5651_1_361 g) (ec24948_5651_1_1081 g T) (ec24948_5651_1_1261 g T)

theorem ec24948_5651_1_1282 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_807 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_918 ec24948_5651_1_807) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_918 ec24948_5651_1_807 Bool.false Bool.false (ec24948_5651_1_1273 g T)

theorem ec24948_5651_1_1283 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_394 (ec24948_5651_1_1036 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_394 ec24948_5651_1_472 (ec24948_5651_1_1036 g T) (ec24948_5651_1_1279 g T)

theorem ec24948_5651_1_1284 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_394) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_394 ec24948_5651_1_472 (ec24948_5651_1_1036 g T) (ec24948_5651_1_1279 g T)

theorem ec24948_5651_1_1285 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) ec24948_5651_1_472 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_394) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_394 ec24948_5651_1_472 (ec24948_5651_1_1036 g T) (ec24948_5651_1_1279 g T)

theorem ec24948_5651_1_1286 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_1023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_919 ec24948_5651_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_919 ec24948_5651_1_1023 Bool.false Bool.false (ec24948_5651_1_1276 g T)

theorem ec24948_5651_1_1293 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_73 g) ec24948_5651_1_644 → @LE.le.{0} Real Real.instLE ec24948_5651_1_472 (ec24948_5651_1_73 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_652 ec24948_5651_1_644) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1128 g T ec24948_5651_1_472 (ec24948_5651_1_73 g) ec24948_5651_1_652 ec24948_5651_1_644 (ec24948_5651_1_1284 g T)

theorem ec24948_5651_1_1294 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_73 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_379) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_379 (ec24948_5651_1_73 g) (ec24948_5651_1_1031 g T) (ec24948_5651_1_1283 g T)

theorem ec24948_5651_1_1295 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_379 (ec24948_5651_1_1031 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_379 (ec24948_5651_1_73 g) (ec24948_5651_1_1031 g T) (ec24948_5651_1_1283 g T)

theorem ec24948_5651_1_1296 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_73 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_379) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_379 (ec24948_5651_1_73 g) (ec24948_5651_1_1031 g T) (ec24948_5651_1_1283 g T)

theorem ec24948_5651_1_1299 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24948_5651_1_73 g))) (Nat.mul (nat_lit 4) ec24948_5651_1_646) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1131 g T (ec24948_5651_1_73 g) ec24948_5651_1_646 (nat_lit 4) (ec24948_5651_1_1294 g T)

theorem ec24948_5651_1_1300 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) ec24948_5651_1_85 ec24948_5651_1_695 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_73 g) ec24948_5651_1_85) (Nat.add ec24948_5651_1_644 ec24948_5651_1_695) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1125 g T (ec24948_5651_1_73 g) ec24948_5651_1_85 ec24948_5651_1_644 ec24948_5651_1_695 (ec24948_5651_1_1296 g T)

theorem ec24948_5651_1_1302 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_353 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_352) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_352 (ec24948_5651_1_353 g) (ec24948_5651_1_1025 g T) (ec24948_5651_1_1295 g T)

theorem ec24948_5651_1_1303 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_353 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_352) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_352 (ec24948_5651_1_353 g) (ec24948_5651_1_1025 g T) (ec24948_5651_1_1295 g T)

theorem ec24948_5651_1_1304 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_352 (ec24948_5651_1_1025 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_352 (ec24948_5651_1_353 g) (ec24948_5651_1_1025 g T) (ec24948_5651_1_1295 g T)

theorem ec24948_5651_1_1308 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_168 g) (ec24948_5651_1_134 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_679 ec24948_5651_1_713) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1256 g T (ec24948_5651_1_1120 g T ec24948_5651_1_475 (ec24948_5651_1_103 g) (ec24948_5651_1_1102 g T) (ec24948_5651_1_1207 g T))

theorem ec24948_5651_1_1309 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_679 ec24948_5651_1_713) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1308 g T (ec24948_5651_1_122 g)

theorem ec24948_5651_1_1310 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_353 g) ec24948_5651_1_635 → @Eq.{1} Real (ec24948_5651_1_353 g) (ec24948_5651_1_143 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_653 ec24948_5651_1_635) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T (ec24948_5651_1_143 g) (ec24948_5651_1_353 g) ec24948_5651_1_653 ec24948_5651_1_635 (ec24948_5651_1_1299 g T)

theorem ec24948_5651_1_1312 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_103 g) ec24948_5651_1_714 → @Eq.{1} Real (ec24948_5651_1_103 g) (ec24948_5651_1_353 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_637 ec24948_5651_1_714) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T (ec24948_5651_1_353 g) (ec24948_5651_1_103 g) ec24948_5651_1_637 ec24948_5651_1_714 (ec24948_5651_1_1302 g T)

theorem ec24948_5651_1_1313 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_490 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_331) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_331 (ec24948_5651_1_490 g T) (ec24948_5651_1_1002 g T) (ec24948_5651_1_1304 g T)

theorem ec24948_5651_1_1314 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_331 (ec24948_5651_1_1002 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_331 (ec24948_5651_1_490 g T) (ec24948_5651_1_1002 g T) (ec24948_5651_1_1304 g T)

theorem ec24948_5651_1_1315 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_490 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_331) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_331 (ec24948_5651_1_490 g T) (ec24948_5651_1_1002 g T) (ec24948_5651_1_1304 g T)

theorem ec24948_5651_1_1316 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_892) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_892 Bool.false (nat_lit 63) (ec24948_5651_1_1309 g T)

theorem ec24948_5651_1_1320 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_486 ec24948_5651_1_533) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1254 g T (ec24948_5651_1_1080 g T ec24948_5651_1_519 Bool.false (nat_lit 1) (ec24948_5651_1_1078 g T (ec24948_5651_1_484 g T) (ec24948_5651_1_548 g T) ec24948_5651_1_320 ec24948_5651_1_415 (ec24948_5651_1_1065 g T ec24948_5651_1_37 (ec24948_5651_1_484 g T) (ec24948_5651_1_423 g T) (ec24948_5651_1_1204 g T)) (ec24948_5651_1_1062 g T ec24948_5651_1_214 (ec24948_5651_1_548 g T) (ec24948_5651_1_997 g T) (ec24948_5651_1_1163 g T)) (ec24948_5651_1_1017 g T)))

theorem ec24948_5651_1_1324 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_296 (ec24948_5651_1_989 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_296 (ec24948_5651_1_334 g) (ec24948_5651_1_989 g T) (ec24948_5651_1_1314 g T)

theorem ec24948_5651_1_1325 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_334 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_296) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_296 (ec24948_5651_1_334 g) (ec24948_5651_1_989 g T) (ec24948_5651_1_1314 g T)

theorem ec24948_5651_1_1326 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_334 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_296) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_296 (ec24948_5651_1_334 g) (ec24948_5651_1_989 g T) (ec24948_5651_1_1314 g T)

theorem ec24948_5651_1_1330 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_998 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_896 ec24948_5651_1_998) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_896 ec24948_5651_1_998 Bool.false Bool.false (ec24948_5651_1_1316 g T)

theorem ec24948_5651_1_1333 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) ec24948_5651_1_660 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_739 ec24948_5651_1_660) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1079 g T ec24948_5651_1_739 ec24948_5651_1_660 Bool.false Bool.true (ec24948_5651_1_1320 g T)

theorem ec24948_5651_1_1334 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_334 g))) ec24948_5651_1_615 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_5651_1_1123 g T) (ec24948_5651_1_334 g) ec24948_5651_1_615 (ec24948_5651_1_1326 g T)

theorem ec24948_5651_1_1335 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_79 g) ec24948_5651_1_675 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_334 g) (ec24948_5651_1_79 g)) (Nat.add ec24948_5651_1_615 ec24948_5651_1_675) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1125 g T (ec24948_5651_1_334 g) (ec24948_5651_1_79 g) ec24948_5651_1_615 ec24948_5651_1_675 (ec24948_5651_1_1326 g T)

theorem ec24948_5651_1_1337 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_186 g) ec24948_5651_1_867 → @Eq.{1} Real (ec24948_5651_1_334 g) (ec24948_5651_1_186 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_618 ec24948_5651_1_867) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1127 g T (ec24948_5651_1_334 g) (ec24948_5651_1_186 g) ec24948_5651_1_618 ec24948_5651_1_867 (ec24948_5651_1_1325 g T)

theorem ec24948_5651_1_1338 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_123 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_271) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_271 (ec24948_5651_1_123 T) (ec24948_5651_1_977 g T) (ec24948_5651_1_1324 g T)

theorem ec24948_5651_1_1339 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_123 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_271) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_271 (ec24948_5651_1_123 T) (ec24948_5651_1_977 g T) (ec24948_5651_1_1324 g T)

theorem ec24948_5651_1_1340 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_271 (ec24948_5651_1_977 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_271 (ec24948_5651_1_123 T) (ec24948_5651_1_977 g T) (ec24948_5651_1_1324 g T)

theorem ec24948_5651_1_1344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_361 g) ec24948_5651_1_664 → @Eq.{1} Real (ec24948_5651_1_361 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_334 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_615 ec24948_5651_1_664) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_334 g)) (ec24948_5651_1_361 g) ec24948_5651_1_615 ec24948_5651_1_664 (ec24948_5651_1_1334 g T)

theorem ec24948_5651_1_1345 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_79 g)) ec24948_5651_1_674 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_123 T) (ec24948_5651_1_79 g))) (Nat.add ec24948_5651_1_611 ec24948_5651_1_674) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1132 g T (ec24948_5651_1_123 T) (ec24948_5651_1_79 g) ec24948_5651_1_611 ec24948_5651_1_674 (ec24948_5651_1_1339 g T)

theorem ec24948_5651_1_1346 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_168 g) ec24948_5651_1_677 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_123 T) (ec24948_5651_1_168 g)) (Nat.add ec24948_5651_1_608 ec24948_5651_1_677) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1125 g T (ec24948_5651_1_123 T) (ec24948_5651_1_168 g) ec24948_5651_1_608 ec24948_5651_1_677 (ec24948_5651_1_1338 g T)

theorem ec24948_5651_1_1350 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_333 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_246) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_246 (ec24948_5651_1_333 g T) (ec24948_5651_1_962 g T) (ec24948_5651_1_1340 g T)

theorem ec24948_5651_1_1351 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_333 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_246) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_246 (ec24948_5651_1_333 g T) (ec24948_5651_1_962 g T) (ec24948_5651_1_1340 g T)

theorem ec24948_5651_1_1352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_246 (ec24948_5651_1_962 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_246 (ec24948_5651_1_333 g T) (ec24948_5651_1_962 g T) (ec24948_5651_1_1340 g T)

theorem ec24948_5651_1_1353 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_90 ec24948_5651_1_218 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_915 ec24948_5651_1_683) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1258 g T (ec24948_5651_1_1231 g T)

theorem ec24948_5651_1_1354 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_915 ec24948_5651_1_683) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1353 g T ec24948_5651_1_238

theorem ec24948_5651_1_1356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_278 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_224) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_224 (ec24948_5651_1_278 g T) (ec24948_5651_1_935 g T) (ec24948_5651_1_1352 g T)

theorem ec24948_5651_1_1357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_278 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_224) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_224 (ec24948_5651_1_278 g T) (ec24948_5651_1_935 g T) (ec24948_5651_1_1352 g T)

theorem ec24948_5651_1_1358 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_224 (ec24948_5651_1_935 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_224 (ec24948_5651_1_278 g T) (ec24948_5651_1_935 g T) (ec24948_5651_1_1352 g T)

theorem ec24948_5651_1_1359 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_281 g T) ec24948_5651_1_838 → @Eq.{1} Real (ec24948_5651_1_333 g T) (ec24948_5651_1_281 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_592 ec24948_5651_1_838) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1127 g T (ec24948_5651_1_333 g T) (ec24948_5651_1_281 g T) ec24948_5651_1_592 ec24948_5651_1_838 (ec24948_5651_1_1350 g T)

theorem ec24948_5651_1_1360 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_982) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_982 Bool.false (nat_lit 127) (ec24948_5651_1_1354 g T)

theorem ec24948_5651_1_1364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_361 g)) ec24948_5651_1_663 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_278 g T) (ec24948_5651_1_361 g))) (Nat.add ec24948_5651_1_577 ec24948_5651_1_663) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1132 g T (ec24948_5651_1_278 g T) (ec24948_5651_1_361 g) ec24948_5651_1_577 ec24948_5651_1_663 (ec24948_5651_1_1356 g T)

theorem ec24948_5651_1_1365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_191 (ec24948_5651_1_861 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_191 (ec24948_5651_1_420 g) (ec24948_5651_1_861 g T) (ec24948_5651_1_1358 g T)

theorem ec24948_5651_1_1366 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_420 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_191 (ec24948_5651_1_420 g) (ec24948_5651_1_861 g T) (ec24948_5651_1_1358 g T)

theorem ec24948_5651_1_1367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_420 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_191 (ec24948_5651_1_420 g) (ec24948_5651_1_861 g T) (ec24948_5651_1_1358 g T)

theorem ec24948_5651_1_1368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_103 g) (ec24948_5651_1_353 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_637 ec24948_5651_1_714) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1312 g T (ec24948_5651_1_1119 g T ec24948_5651_1_475 (ec24948_5651_1_103 g) (ec24948_5651_1_1102 g T) (ec24948_5651_1_1207 g T))

theorem ec24948_5651_1_1369 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_637 ec24948_5651_1_714) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1368 g T (ec24948_5651_1_403 g)

theorem ec24948_5651_1_1370 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_436 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_150) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_150 (ec24948_5651_1_436 g T) (ec24948_5651_1_786 g T) (ec24948_5651_1_1365 g T)

theorem ec24948_5651_1_1371 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_436 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_150) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_150 (ec24948_5651_1_436 g T) (ec24948_5651_1_786 g T) (ec24948_5651_1_1365 g T)

theorem ec24948_5651_1_1372 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_150 (ec24948_5651_1_786 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_150 (ec24948_5651_1_436 g T) (ec24948_5651_1_786 g T) (ec24948_5651_1_1365 g T)

theorem ec24948_5651_1_1373 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_382 g) ec24948_5651_1_837 → @Eq.{1} Real (ec24948_5651_1_420 g) (ec24948_5651_1_382 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_559 ec24948_5651_1_837) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1127 g T (ec24948_5651_1_420 g) (ec24948_5651_1_382 g) ec24948_5651_1_559 ec24948_5651_1_837 (ec24948_5651_1_1366 g T)

theorem ec24948_5651_1_1374 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_871) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_871 Bool.false (nat_lit 63) (ec24948_5651_1_1369 g T)

theorem ec24948_5651_1_1376 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (ec24948_5651_1_623 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_105 (ec24948_5651_1_623 g T) ec24948_5651_1_469 (ec24948_5651_1_1372 g T)

theorem ec24948_5651_1_1377 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_623 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_105 (ec24948_5651_1_623 g T) ec24948_5651_1_469 (ec24948_5651_1_1372 g T)

theorem ec24948_5651_1_1378 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_105 ec24948_5651_1_469 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_105 (ec24948_5651_1_623 g T) ec24948_5651_1_469 (ec24948_5651_1_1372 g T)

theorem ec24948_5651_1_1382 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_73 g) ec24948_5651_1_85) (Nat.add ec24948_5651_1_644 ec24948_5651_1_695) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1300 g T (ec24948_5651_1_1119 g T ec24948_5651_1_452 ec24948_5651_1_85 (ec24948_5651_1_1097 g T) (ec24948_5651_1_1214 g T))

theorem ec24948_5651_1_1383 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_333 g T) ec24948_5651_1_593 → @Eq.{1} Real (ec24948_5651_1_436 g T) (ec24948_5651_1_333 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_547 ec24948_5651_1_593) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1127 g T (ec24948_5651_1_436 g T) (ec24948_5651_1_333 g T) ec24948_5651_1_547 ec24948_5651_1_593 (ec24948_5651_1_1371 g T)

theorem ec24948_5651_1_1384 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_420 g) ec24948_5651_1_558 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_436 g T) (ec24948_5651_1_420 g)) (Nat.add ec24948_5651_1_546 ec24948_5651_1_558) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1125 g T (ec24948_5651_1_436 g T) (ec24948_5651_1_420 g) ec24948_5651_1_546 ec24948_5651_1_558 (ec24948_5651_1_1370 g T)

theorem ec24948_5651_1_1385 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_472 ec24948_5651_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_686 ec24948_5651_1_657) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1242 g T (ec24948_5651_1_1285 g T)

theorem ec24948_5651_1_1386 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_686 ec24948_5651_1_657) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1385 g T ec24948_5651_1_650

theorem ec24948_5651_1_1387 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_974 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_879 ec24948_5651_1_974) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_879 ec24948_5651_1_974 Bool.false Bool.false (ec24948_5651_1_1374 g T)

theorem ec24948_5651_1_1389 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 ec24948_5651_1_17) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T ec24948_5651_1_17 ec24948_5651_1_347 ec24948_5651_1_223 (ec24948_5651_1_1378 g T)

theorem ec24948_5651_1_1390 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_17 ec24948_5651_1_223 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1122 g T ec24948_5651_1_17 ec24948_5651_1_347 ec24948_5651_1_223 (ec24948_5651_1_1378 g T)

theorem ec24948_5651_1_1391 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) ec24948_5651_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 ec24948_5651_1_17) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T ec24948_5651_1_17 ec24948_5651_1_347 ec24948_5651_1_223 (ec24948_5651_1_1378 g T)

theorem ec24948_5651_1_1392 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_605 g T) ec24948_5651_1_790 → @Eq.{1} Real (ec24948_5651_1_623 g T) (ec24948_5651_1_605 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_536 ec24948_5651_1_790) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1127 g T (ec24948_5651_1_623 g T) (ec24948_5651_1_605 g T) ec24948_5651_1_536 ec24948_5651_1_790 (ec24948_5651_1_1377 g T)

theorem ec24948_5651_1_1393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_869) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_869 Bool.false (nat_lit 127) (ec24948_5651_1_1386 g T)

theorem ec24948_5651_1_1395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) ec24948_5651_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1119 g T (nat_lit 1) ec24948_5651_1_131 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48848)) (ec24948_5651_1_1390 g T)

theorem ec24948_5651_1_1396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_508 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1120 g T (nat_lit 1) ec24948_5651_1_131 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48848)) (ec24948_5651_1_1390 g T)

theorem ec24948_5651_1_1397 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24948_5651_1_347)) (Nat.mul (nat_lit 594) ec24948_5651_1_528) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1131 g T ec24948_5651_1_347 ec24948_5651_1_528 (nat_lit 594) (ec24948_5651_1_1389 g T)

theorem ec24948_5651_1_1398 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) ec24948_5651_1_77 ec24948_5651_1_725 → @Eq.{1} Real ec24948_5651_1_77 ec24948_5651_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_528 ec24948_5651_1_725) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T ec24948_5651_1_347 ec24948_5651_1_77 ec24948_5651_1_528 ec24948_5651_1_725 (ec24948_5651_1_1389 g T)

theorem ec24948_5651_1_1402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_985 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_873 ec24948_5651_1_985) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_873 ec24948_5651_1_985 Bool.false Bool.false (ec24948_5651_1_1393 g T)

theorem ec24948_5651_1_1404 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) ec24948_5651_1_347 ec24948_5651_1_531 → @Eq.{1} Real ec24948_5651_1_347 ec24948_5651_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_520 ec24948_5651_1_531) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T ec24948_5651_1_131 ec24948_5651_1_347 ec24948_5651_1_520 ec24948_5651_1_531 (ec24948_5651_1_1396 g T)

theorem ec24948_5651_1_1405 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) ec24948_5651_1_128 ec24948_5651_1_728 → @LE.le.{0} Real Real.instLE ec24948_5651_1_376 ec24948_5651_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_537 ec24948_5651_1_728) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1128 g T ec24948_5651_1_376 ec24948_5651_1_128 ec24948_5651_1_537 ec24948_5651_1_728 (ec24948_5651_1_1397 g T)

theorem ec24948_5651_1_1408 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5651_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add (nat_lit 0) ec24948_5651_1_524) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5651_1_1123 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5651_1_131 (nat_lit 0) ec24948_5651_1_524 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5651_1_1123 g T)) (ec24948_5651_1_1395 g T)

theorem ec24948_5651_1_1409 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add (nat_lit 0) ec24948_5651_1_524) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1408 g T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec24948_5651_1_1413 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_490 g T)) (ec24948_5651_1_517 ec24948_5651_1_331) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48848) ec24948_5651_1_508 (Nat.add (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) (Nat.mul (Nat.succ n) (Nat.add (ec24948_5651_1_517 ec24948_5651_1_331) (ec24948_5651_1_518 ec24948_5651_1_105))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) Bool.true → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_623 g T) (ec24948_5651_1_490 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) (ec24948_5651_1_623 g T) (ec24948_5651_1_490 g T) (ec24948_5651_1_518 ec24948_5651_1_105) (ec24948_5651_1_517 ec24948_5651_1_331) (ec24948_5651_1_1376 g T)

theorem ec24948_5651_1_1414 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_77 ec24948_5651_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_528 ec24948_5651_1_725) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1398 g T (ec24948_5651_1_1188 g T)

theorem ec24948_5651_1_1415 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_528 ec24948_5651_1_725) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1414 g T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec24948_5651_1_1416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 3993)) ec24948_5651_1_530) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_530 Bool.true (nat_lit 3993) (ec24948_5651_1_1409 g T)

theorem ec24948_5651_1_1420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 1023)) ec24948_5651_1_840) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_840 Bool.false (nat_lit 1023) (ec24948_5651_1_1415 g T)

theorem ec24948_5651_1_1424 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_841 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_850 ec24948_5651_1_841) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_850 ec24948_5651_1_841 Bool.false Bool.false (ec24948_5651_1_1420 g T)

theorem ec24948_5651_1_1427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec24948_5651_1_472 (ec24948_5651_1_73 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_652 ec24948_5651_1_644) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1293 g T (ec24948_5651_1_1296 g T)

theorem ec24948_5651_1_1431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_123 T) (ec24948_5651_1_168 g)) (Nat.add ec24948_5651_1_608 ec24948_5651_1_677) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1346 g T (ec24948_5651_1_1247 g T)

theorem ec24948_5651_1_1432 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_334 g) (ec24948_5651_1_79 g)) (Nat.add ec24948_5651_1_615 ec24948_5651_1_675) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1335 g T (ec24948_5651_1_1260 g T)

theorem ec24948_5651_1_1433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec24948_5651_1_376 ec24948_5651_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_537 ec24948_5651_1_728) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1405 g T (ec24948_5651_1_1126 g T ec24948_5651_1_80 ec24948_5651_1_722 (nat_lit 256) (ec24948_5651_1_1119 g T ec24948_5651_1_487 ec24948_5651_1_80 (ec24948_5651_1_1111 g T) (ec24948_5651_1_1187 g T)))

theorem ec24948_5651_1_1434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_537 ec24948_5651_1_728) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1433 g T ec24948_5651_1_243

theorem ec24948_5651_1_1436 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 4)) ec24948_5651_1_845) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_845 Bool.false (nat_lit 4) (ec24948_5651_1_1434 g T)

theorem ec24948_5651_1_1437 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_123 T) (ec24948_5651_1_79 g))) (Nat.add ec24948_5651_1_611 ec24948_5651_1_674) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1345 g T (ec24948_5651_1_1262 g T)

theorem ec24948_5651_1_1446 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_540 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_858 ec24948_5651_1_540) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_858 ec24948_5651_1_540 Bool.false Bool.true (ec24948_5651_1_1436 g T)

theorem ec24948_5651_1_1447 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_278 g T) ec24948_5651_1_580 → @Eq.{1} Real (ec24948_5651_1_278 g T) (ec24948_5651_1_161 T (ec24948_5651_1_79 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_830 ec24948_5651_1_580) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T (ec24948_5651_1_161 T (ec24948_5651_1_79 g)) (ec24948_5651_1_278 g T) ec24948_5651_1_830 ec24948_5651_1_580 (ec24948_5651_1_1437 g T)

theorem ec24948_5651_1_1448 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_361 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_334 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_615 ec24948_5651_1_664) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1344 g T (ec24948_5651_1_1278 g T)

theorem ec24948_5651_1_1449 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_615 ec24948_5651_1_664) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1448 g T (ec24948_5651_1_327 g).1

theorem ec24948_5651_1_1450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_353 g) (ec24948_5651_1_143 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_653 ec24948_5651_1_635) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1310 g T (ec24948_5651_1_1303 g T)

theorem ec24948_5651_1_1451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_653 ec24948_5651_1_635) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1450 g T (ec24948_5651_1_257 g)

theorem ec24948_5651_1_1458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_832) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_832 Bool.false (nat_lit 63) (ec24948_5651_1_1449 g T)

theorem ec24948_5651_1_1460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_839) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_839 Bool.false (nat_lit 63) (ec24948_5651_1_1451 g T)

theorem ec24948_5651_1_1462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_278 g T) (ec24948_5651_1_361 g))) (Nat.add ec24948_5651_1_577 ec24948_5651_1_663) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1364 g T (ec24948_5651_1_1277 g T)

theorem ec24948_5651_1_1468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (ec24948_5651_1_490 g T) ec24948_5651_1_629 → @Eq.{1} Real (ec24948_5651_1_490 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_278 g T) (ec24948_5651_1_361 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_826 ec24948_5651_1_629) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1129 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_278 g T) (ec24948_5651_1_361 g)) (ec24948_5651_1_490 g T) ec24948_5651_1_826 ec24948_5651_1_629 (ec24948_5651_1_1462 g T)

theorem ec24948_5651_1_1499 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_334 g) (ec24948_5651_1_186 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_618 ec24948_5651_1_867) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1337 g T (ec24948_5651_1_1382 g T)

theorem ec24948_5651_1_1506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_436 g T) (ec24948_5651_1_333 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_547 ec24948_5651_1_593) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1383 g T (ec24948_5651_1_1351 g T)

theorem ec24948_5651_1_1509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48848) ec24948_5651_1_508 (Nat.add (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) (Nat.mul (Nat.succ n) (Nat.add (ec24948_5651_1_517 ec24948_5651_1_331) (ec24948_5651_1_518 ec24948_5651_1_105))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) Bool.true → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_623 g T) (ec24948_5651_1_490 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1413 g T (ec24948_5651_1_1315 g T)

theorem ec24948_5651_1_1510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48848) ec24948_5651_1_508 (Nat.add (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) (Nat.mul (Nat.succ (nat_lit 63)) (Nat.add (ec24948_5651_1_517 ec24948_5651_1_331) (ec24948_5651_1_518 ec24948_5651_1_105))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) Bool.true → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_623 g T) (ec24948_5651_1_490 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1509 g T (nat_lit 63)

theorem ec24948_5651_1_1511 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) Bool.true → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_623 g T) (ec24948_5651_1_490 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1510 g T (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_5651_1_1512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_547 ec24948_5651_1_593) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1506 g T (ec24948_5651_1_1109 g T)

theorem ec24948_5651_1_1520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_797) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_797 Bool.false (nat_lit 63) (ec24948_5651_1_1512 g T)

theorem ec24948_5651_1_1521 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_436 g T) (ec24948_5651_1_420 g)) (Nat.add ec24948_5651_1_546 ec24948_5651_1_558) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1384 g T (ec24948_5651_1_1367 g T)

theorem ec24948_5651_1_1532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_873 ec24948_5651_1_985) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1402 g T (ec24948_5651_1_1360 g T)

theorem ec24948_5651_1_1539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_1082 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1030 ec24948_5651_1_1082) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_1030 ec24948_5651_1_1082 Bool.false Bool.false (ec24948_5651_1_1532 g T)

theorem ec24948_5651_1_1547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_347 ec24948_5651_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_520 ec24948_5651_1_531) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1404 g T (ec24948_5651_1_1391 g T)

theorem ec24948_5651_1_1550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_520 ec24948_5651_1_531) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1547 g T ec24948_5651_1_440

theorem ec24948_5651_1_1553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 3993)) ec24948_5651_1_752) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_752 Bool.false (nat_lit 3993) (ec24948_5651_1_1550 g T)

theorem ec24948_5651_1_1554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_333 g T) (ec24948_5651_1_281 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_592 ec24948_5651_1_838) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1359 g T (ec24948_5651_1_1431 g T)

theorem ec24948_5651_1_1556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_849 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_765 ec24948_5651_1_849) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_765 ec24948_5651_1_849 Bool.false Bool.false (ec24948_5651_1_1553 g T)

theorem ec24948_5651_1_1558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_490 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_278 g T) (ec24948_5651_1_361 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_826 ec24948_5651_1_629) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1468 g T (ec24948_5651_1_1313 g T)

theorem ec24948_5651_1_1561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_420 g) (ec24948_5651_1_382 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_559 ec24948_5651_1_837) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1373 g T (ec24948_5651_1_1432 g T)

theorem ec24948_5651_1_1563 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_278 g T) (ec24948_5651_1_161 T (ec24948_5651_1_79 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_830 ec24948_5651_1_580) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1447 g T (ec24948_5651_1_1357 g T)

theorem ec24948_5651_1_1564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_830 ec24948_5651_1_580) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1563 g T ((ec24948_5651_1_171 g T).2.2.2.2.2.2.2.2.2.2.1 (ec24948_5651_1_631 g T hT))

theorem ec24948_5651_1_1568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_943) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_943 Bool.false (nat_lit 63) (ec24948_5651_1_1564 g T hT)

theorem ec24948_5651_1_1572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_948 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_947 ec24948_5651_1_948) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_947 ec24948_5651_1_948 Bool.false Bool.false (ec24948_5651_1_1568 g T hT)

theorem ec24948_5651_1_1583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_918 ec24948_5651_1_807) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1282 g T (ec24948_5651_1_1520 g T)

theorem ec24948_5651_1_1587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_858 ec24948_5651_1_540) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1446 g T (ec24948_5651_1_1416 g T)

theorem ec24948_5651_1_1589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_1028 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_946 ec24948_5651_1_1028) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_946 ec24948_5651_1_1028 Bool.true Bool.false (ec24948_5651_1_1587 g T)

theorem ec24948_5651_1_1591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_850 ec24948_5651_1_841) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1424 g T (ec24948_5651_1_1458 g T)

theorem ec24948_5651_1_1592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_1039 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_991 ec24948_5651_1_1039) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_991 ec24948_5651_1_1039 Bool.false Bool.false (ec24948_5651_1_1591 g T)

theorem ec24948_5651_1_1601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_623 g T) (ec24948_5651_1_605 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_536 ec24948_5651_1_790) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1392 g T (ec24948_5651_1_1521 g T)

theorem ec24948_5651_1_1622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_896 ec24948_5651_1_998) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1330 g T (ec24948_5651_1_1583 g T)

theorem ec24948_5651_1_1630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_765 ec24948_5651_1_849) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1556 g T (ec24948_5651_1_1460 g T)

theorem ec24948_5651_1_1656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_879 ec24948_5651_1_974) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1387 g T (ec24948_5651_1_1630 g T)

theorem ec24948_5651_1_1672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_991 ec24948_5651_1_1039) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1592 g T (ec24948_5651_1_1622 g T)

theorem ec24948_5651_1_1674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_946 ec24948_5651_1_1028) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1589 g T (ec24948_5651_1_1656 g T)

theorem ec24948_5651_1_1676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_1100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1090 ec24948_5651_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_1090 ec24948_5651_1_1100 Bool.true Bool.false (ec24948_5651_1_1674 g T)

theorem ec24948_5651_1_1687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1090 ec24948_5651_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1676 g T (ec24948_5651_1_1672 g T)

theorem ec24948_5651_1_1688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_1176 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_1143 ec24948_5651_1_1176 Bool.true Bool.false (ec24948_5651_1_1687 g T)

theorem ec24948_5651_1_1713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1074 g T

theorem ec24948_5651_1_1714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_104 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_556 g T

theorem ec24948_5651_1_1715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T) ec24948_5651_1_104 (ec24948_5651_1_527 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_557 g T

theorem ec24948_5651_1_1716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_215 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_129 g T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_215 g) (ec24948_5651_1_129 g T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_215 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_129 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_215 g) (ec24948_5651_1_129 g T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_215 g) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_215 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_215 g) (ec24948_5651_1_129 g T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_129 g T) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_129 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_215 g) (ec24948_5651_1_129 g T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_215 g) (ec24948_5651_1_129 g T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_215 g) (ec24948_5651_1_129 g T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_215 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_129 g T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_215 g) (ec24948_5651_1_129 g T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_215 g) (ec24948_5651_1_129 g T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_215 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_129 g T)))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_364 g T

theorem ec24948_5651_1_1717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T

theorem ec24948_5651_1_1718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T

theorem ec24948_5651_1_1719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T) ec24948_5651_1_41 (ec24948_5651_1_207 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_875 g T

theorem ec24948_5651_1_1721 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec24948_5651_1_58 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_91 g T

theorem ec24948_5651_1_1723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_268 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1065 g T

theorem ec24948_5651_1_1724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_104 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_552 g T

theorem ec24948_5651_1_1726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_249 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1044 g T

theorem ec24948_5651_1_1727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1079 g T

theorem ec24948_5651_1_1728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1049 g T

theorem ec24948_5651_1_1731 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), Not (@LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T)) → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_1725 g T) (ec24948_5651_1_1709 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec24948_5651_1_1709 g T) (ec24948_5651_1_1725 g T) h

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


