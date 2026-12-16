-- Prove2me | Definitions.hex_e9.hex_64.Def_OAIQ844VE285
-- name    : OAIQ844VE285
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:54:20.457488+00:00
-- url     : https://prove2.me/theorems/e9649262-0478-54e6-a2e7-caf39a8cc3d0
-- title:
--   Definitions bundle OAIQ844VE285 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 40 declarations of OpenAI's Lean: 25 definitions and 15 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_241`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_267`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_304`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_387`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_404`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_407`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_424`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_431`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_457`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_461`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_479`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_486`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_659`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_223`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_224`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_225`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_226`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_227`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_228`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_229`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_230`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_231`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_232`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_233`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_234`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Transfer_GaloisAction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GaloisAction.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE268`, `OAIQ844VE270` and `OAIQ844VE271` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE298`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.MinimalAxioms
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
import Mathlib.Algebra.Order.Ring.StandardPart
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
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
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6b.hex_c9.Def_OAIQ844VE268
import Definitions.hex_54.hex_d1.Def_OAIQ844VE270
import Definitions.hex_4c.hex_ae.Def_OAIQ844VE271

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

@[reducible] noncomputable def ec24948_3334_1_241 :
    Nat :=
  Nat.mul (nat_lit 70) ec24948_3334_1_183

@[reducible] noncomputable def ec24948_3334_1_267 :
    Nat :=
  ec24948_3334_1_150 ec24948_3334_1_74

@[reducible] noncomputable def ec24948_3334_1_304 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_227

@[reducible] noncomputable def ec24948_3334_1_387 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_3334_1_334

@[reducible] noncomputable def ec24948_3334_1_404 :
    Nat :=
  ec24948_3334_1_297 ec24948_3334_1_1

@[reducible] noncomputable def ec24948_3334_1_407 :
    Nat :=
  ec24948_3334_1_294 ec24948_3334_1_14

@[reducible] noncomputable def ec24948_3334_1_424 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_3334_1_407

@[reducible] noncomputable def ec24948_3334_1_431 :
    Nat :=
  ec24948_3334_1_294 ec24948_3334_1_133

@[reducible] noncomputable def ec24948_3334_1_457 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 30729)) ec24948_3334_1_387

@[reducible] noncomputable def ec24948_3334_1_461 :
    Nat :=
  Nat.mul (nat_lit 35) ec24948_3334_1_431

@[reducible] noncomputable def ec24948_3334_1_479 :
    Nat :=
  ec24948_3334_1_294 ec24948_3334_1_177

@[reducible] noncomputable def ec24948_3334_1_486 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63999)) ec24948_3334_1_424

@[reducible] noncomputable def ec24948_3334_1_659 :
    Nat :=
  Nat.add ec24948_3334_1_486 ec24948_3334_1_457

theorem ec24948_3334_1_700 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1752) ec24948_3334_1_163 ec24948_3334_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1752) ec24948_3334_1_163 ec24948_3334_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1752) ec24948_3334_1_163 ec24948_3334_1_614

theorem ec24948_3334_1_707 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1752) ec24948_3334_1_163 ec24948_3334_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1752) ec24948_3334_1_163 ec24948_3334_1_614) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1752) ec24948_3334_1_163 ec24948_3334_1_614

theorem ec24948_3334_1_720 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_3334_1_718

theorem ec24948_3334_1_729 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_718 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_3334_1_718

theorem ec24948_3334_1_730 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_3334_1_718 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_3334_1_718 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_3334_1_718

theorem ec24948_3334_1_746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec24948_3334_1_125 ec24948_3334_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec24948_3334_1_125 ec24948_3334_1_685) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec24948_3334_1_125 ec24948_3334_1_685

theorem ec24948_3334_1_747 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec24948_3334_1_125 ec24948_3334_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec24948_3334_1_125 ec24948_3334_1_685) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec24948_3334_1_125 ec24948_3334_1_685

theorem ec24948_3334_1_757 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_3334_1_751

theorem ec24948_3334_1_760 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_751 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_3334_1_751

theorem ec24948_3334_1_883 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_3334_1_872 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_3334_1_872 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_3334_1_872

theorem ec24948_3334_1_885 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_872 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_872 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_3334_1_872

theorem ec24948_3334_1_888 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_872 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_3334_1_872 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_3334_1_872

theorem ec24948_3334_1_991 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397256) ec24948_3334_1_258 (ec24948_3334_1_892 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397256) ec24948_3334_1_258 (ec24948_3334_1_892 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_258 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1397256) ec24948_3334_1_258 (ec24948_3334_1_892 g)

theorem ec24948_3334_1_1086 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_3334_1_1059 g a A) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_3334_1_1059 g a A) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_3334_1_1059 g a A) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_3334_1_1059 g a A) → @LE.le.{0} Real Real.instLE (ec24948_3334_1_1059 g a A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_1059 g a A)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_1059 g a A))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1059 g a A)).2

theorem ec24948_3334_1_1212 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_1209 g a A) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_3334_1_1209 g a A) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec24948_3334_1_1209 g a A)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_GaloisAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite Galois action

See also `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct`. For a family of Galois
extensions N of ℚ, the internal Galois group acts on `M.ty N`
with invariants the internal rationals; also a relative
fixed-point property holds for intermediate fields. In case
of bounded degree, the group is externally finite.

`Symmetry` packages this abstractly, with conjugates of an
embedding of a given subfield F. `symmetry` gives it as a
model event.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

namespace Galois

variable {N} {M : ManySortedModel C}

variable (N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_223 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.Generic.cons.{u} C (ec23990_3402_1_222.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_220.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_224 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_222.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_222.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M → ec23990_3402_1_220.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_220.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{u} C (ec23990_3402_1_222.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_220.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_225 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_14.{u} C (ec23990_3402_1_46.{u} C N ec_h2 ec_h3 (ec23990_3402_1_80.{u} C N ec_h2 ec_h3 (@ec23990_3402_1_95.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_151.{u} C N ec_h2 ec_h3 (ec23990_3402_1_204.{u} C N ec_h2 ec_h3 (ec23990_3402_1_207.{u} C N ec_h2 ec_h3 (ec23990_3402_1_189.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_178.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_207.{u} C N ec_h2 ec_h3 (ec23990_3402_1_151.{u} C N ec_h2 ec_h3 (ec23990_3402_1_204.{u} C N ec_h2 ec_h3 (ec23990_3402_1_189.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_178.{u} C N ec_h2 ec_h3))))))) (ec23990_3402_1_14.{u} C (ec23990_3402_1_46.{u} C N ec_h2 ec_h3 (ec23990_3402_1_81.{u} C N ec_h2 ec_h3 (ec23990_3402_1_102.{u} C N ec_h2 ec_h3 (ec23990_3402_1_203.{u} C N ec_h2 ec_h3 (ec23990_3402_1_198.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_116.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_116.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_14.{u} C (ec23990_3402_1_46.{u} C N ec_h2 ec_h3 (ec23990_3402_1_81.{u} C N ec_h2 ec_h3 (ec23990_3402_1_102.{u} C N ec_h2 ec_h3 (ec23990_3402_1_203.{u} C N ec_h2 ec_h3 (ec23990_3402_1_102.{u} C N ec_h2 ec_h3 (ec23990_3402_1_56.{u} C N ec_h2 ec_h3 (ec23990_3402_1_52.{u} C N ec_h2 ec_h3) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000767001420) (instOfNatNat (nat_lit 1000114000767001420)))) fun (c : C) (a : ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) ↦ @Inv.inv.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_188.{u} C N ec_h2 ec_h3 c) a) (ec23990_3402_1_116.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_116.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_198.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_14.{u} C (ec23990_3402_1_46.{u} C N ec_h2 ec_h3 (ec23990_3402_1_80.{u} C N ec_h2 ec_h3 (@ec23990_3402_1_95.{u} C N ec_h2 ec_h3 N (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) N (ec23990_3402_1_111.{u} C N ec_h2 ec_h3 (ec23990_3402_1_209.{u} C N ec_h2 ec_h3 (@ec23990_3402_1_121.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@ec23990_3402_1_121.{u} C N ec_h2 ec_h3 (ec23990_3402_1_52.{u} C N ec_h2 ec_h3) (ec23990_3402_1_104.{u} C N ec_h2 ec_h3 (ec23990_3402_1_88.{u} C N ec_h2 ec_h3) ec23990_3402_1_30 (ec23990_3402_1_199.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_190.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_185.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_173.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_111.{u} C N ec_h2 ec_h3 (ec23990_3402_1_209.{u} C N ec_h2 ec_h3 (ec23990_3402_1_190.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_111.{u} C N ec_h2 ec_h3 (ec23990_3402_1_209.{u} C N ec_h2 ec_h3 (ec23990_3402_1_185.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_173.{u} C N ec_h2 ec_h3))))))) (ec23990_3402_1_14.{u} C (ec23990_3402_1_32.{u} C N (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_39.{u} C N) N (@ec23990_3402_1_41.{u} C N N N (@ec23990_3402_1_41.{u} C N (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_10.{u} C N) (ec23990_3402_1_45.{u} C N (ec23990_3402_1_50.{u} C N ec_h2 ec_h3) ec23990_3402_1_31 (ec23990_3402_1_208.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_45.{u} C N (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) ec23990_3402_1_34 (ec23990_3402_1_192.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_71.{u} C N)) (ec23990_3402_1_71.{u} C N))) (ec23990_3402_1_14.{u} C (ec23990_3402_1_46.{u} C N ec_h2 ec_h3 (ec23990_3402_1_68.{u} C N ec_h2 ec_h3 (ec23990_3402_1_210.{u} C N ec_h2 ec_h3 (ec23990_3402_1_181.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_181.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_14.{u} C (ec23990_3402_1_46.{u} C N ec_h2 ec_h3 (ec23990_3402_1_64.{u} C N ec_h2 ec_h3 (ec23990_3402_1_79.{u} C N ec_h2 ec_h3 (ec23990_3402_1_98.{u} C N ec_h2 ec_h3 (ec23990_3402_1_211.{u} C N ec_h2 ec_h3 (ec23990_3402_1_100.{u} C N ec_h2 ec_h3 (ec23990_3402_1_196.{u} C N ec_h2 ec_h3 (ec23990_3402_1_176.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_153.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_100.{u} C N ec_h2 ec_h3 (ec23990_3402_1_196.{u} C N ec_h2 ec_h3 (ec23990_3402_1_213.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_212.{u} C N ec_h2 ec_h3)))))) (ec23990_3402_1_14.{u} C (ec23990_3402_1_46.{u} C N ec_h2 ec_h3 (ec23990_3402_1_68.{u} C N ec_h2 ec_h3 (ec23990_3402_1_210.{u} C N ec_h2 ec_h3 (ec23990_3402_1_180.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_180.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_46.{u} C N ec_h2 ec_h3 (ec23990_3402_1_64.{u} C N ec_h2 ec_h3 (ec23990_3402_1_79.{u} C N ec_h2 ec_h3 (ec23990_3402_1_98.{u} C N ec_h2 ec_h3 (ec23990_3402_1_211.{u} C N ec_h2 ec_h3 (ec23990_3402_1_100.{u} C N ec_h2 ec_h3 (ec23990_3402_1_195.{u} C N ec_h2 ec_h3 (ec23990_3402_1_176.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_153.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_100.{u} C N ec_h2 ec_h3 (ec23990_3402_1_195.{u} C N ec_h2 ec_h3 (ec23990_3402_1_213.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_212.{u} C N ec_h2 ec_h3)))))))))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_226 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{u} C (ec23990_3402_1_225.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_227 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (∀ (c : C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{u} C (ec23990_3402_1_225.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{u} C c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{u} C (ec23990_3402_1_225.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{u} C (ec23990_3402_1_225.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_228 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {Q : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_226.{u} C N ec_h2 ec_h3) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_226.{u} C N ec_h2 ec_h3 M → Q M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C Q :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{u} C (ec23990_3402_1_226.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_229 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Generic.cons.{u} C (ec23990_3402_1_226.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_230 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_229.{u} C N ec_h2 ec_h3 (ec23990_3402_1_223.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_231 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_226.{u} C N ec_h2 ec_h3) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_226.{u} C N ec_h2 ec_h3 M → ec23990_3402_1_223.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_223.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_228.{u} C N ec_h2 ec_h3 (ec23990_3402_1_223.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_232 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_165.{u} C N ec_h2 ec_h3) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_165.{u} C N ec_h2 ec_h3 M → ec23990_3402_1_230.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_230.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{u} C (ec23990_3402_1_165.{u} C N ec_h2 ec_h3) (ec23990_3402_1_230.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_233 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.Generic.cons.{u} C (ec23990_3402_1_165.{u} C N ec_h2 ec_h3) (ec23990_3402_1_230.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_234 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C), ec23990_3402_1_233.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_233.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{u} C (ec23990_3402_1_233.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

end Galois

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end


