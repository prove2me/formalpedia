-- Prove2me | Definitions.hex_4c.hex_ae.Def_OAIQ844VE271
-- name    : OAIQ844VE271
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:45:29.502427+00:00
-- url     : https://prove2.me/theorems/4cae37ac-9820-5075-b1c8-68728f4455b9
-- title:
--   Definitions bundle OAIQ844VE271 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 344 declarations of OpenAI's Lean: 325 definitions and 19 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_251`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_255`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_257`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_277`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_281`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_290`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_291`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_299`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_306`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_310`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_311`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_314`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_315`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_318`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_320`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_321`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_323`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_327`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_328`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_330`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_332`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_333` and 285 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Transfer_GainBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GainBound.lean), [`EffectiveVojta_Transfer_GaloisAction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GaloisAction.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE163`, `OAIQ844VE254` and `OAIQ844VE258` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE284`, `OAIQ844VE285` and `OAIQ844VE286`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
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
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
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
import Mathlib.MeasureTheory.Integral.Bochner.Basic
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
import Mathlib.RingTheory.AlgebraicIndependent.Basic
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
import Definitions.hex_86.hex_50.Def_OAIQ844VE163
import Definitions.hex_61.hex_26.Def_OAIQ844VE254
import Definitions.hex_4c.hex_4a.Def_OAIQ844VE258

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec24948_3334_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_165

@[reducible] noncomputable def ec24948_3334_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_163

@[reducible] noncomputable def ec24948_3334_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_192

@[reducible] noncomputable def ec24948_3334_1_200 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_178

@[reducible] noncomputable def ec24948_3334_1_201 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_165

@[reducible] noncomputable def ec24948_3334_1_204 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_168

@[reducible] noncomputable def ec24948_3334_1_205 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_192

@[reducible] noncomputable def ec24948_3334_1_210 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_163

@[reducible] noncomputable def ec24948_3334_1_213 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_168

@[reducible] noncomputable def ec24948_3334_1_220 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_178

theorem ec24948_3334_1_224 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_3334_1_165) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_3334_1_165 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_3334_1_165 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 673028) ec24948_3334_1_165

theorem ec24948_3334_1_228 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_3334_1_178) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_3334_1_178 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_3334_1_178 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_178 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec24948_3334_1_178

theorem ec24948_3334_1_229 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_3334_1_178) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_3334_1_178 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_3334_1_178 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_178 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec24948_3334_1_178

theorem ec24948_3334_1_234 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_3334_1_178), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_3334_1_178 s ec24948_3334_1_178 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec24948_3334_1_178

theorem ec24948_3334_1_237 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_3334_1_165) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_3334_1_165 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_3334_1_165 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 673028) ec24948_3334_1_165 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_3334_1_165 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 673028) ec24948_3334_1_165

@[reducible] noncomputable def ec24948_3334_1_238 :
    Nat :=
  ec24948_3334_1_200 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_240 :
    Nat :=
  ec24948_3334_1_194 (nat_lit 1)

theorem ec24948_3334_1_242 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_3334_1_165) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_3334_1_165 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_3334_1_165 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 673028) ec24948_3334_1_165

@[reducible] noncomputable def ec24948_3334_1_243 :
    Nat :=
  ec24948_3334_1_201 (nat_lit 1)

theorem ec24948_3334_1_248 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_3334_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_3334_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_3334_1_175 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec24948_3334_1_175

@[reducible] noncomputable def ec24948_3334_1_251 :
    Nat :=
  ec24948_3334_1_213 (nat_lit 1)

theorem ec24948_3334_1_252 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_3334_1_165), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_3334_1_165 s ec24948_3334_1_165 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 673028) ec24948_3334_1_165

@[reducible] noncomputable def ec24948_3334_1_255 :
    Nat :=
  ec24948_3334_1_210 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_257 :
    Nat :=
  ec24948_3334_1_197 (nat_lit 1)

theorem ec24948_3334_1_261 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_3334_1_178) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_3334_1_178 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_3334_1_178 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec24948_3334_1_178 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_3334_1_178 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec24948_3334_1_178

@[reducible] noncomputable def ec24948_3334_1_262 :
    Nat :=
  ec24948_3334_1_220 (nat_lit 1)

theorem ec24948_3334_1_264 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_3334_1_178) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_3334_1_178 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec24948_3334_1_178 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec24948_3334_1_178

@[reducible] noncomputable def ec24948_3334_1_266 :
    Nat :=
  ec24948_3334_1_204 (nat_lit 1)

theorem ec24948_3334_1_268 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_3334_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_3334_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_3334_1_175 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec24948_3334_1_175

@[reducible] noncomputable def ec24948_3334_1_277 :
    Nat :=
  ec24948_3334_1_205 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_281 :
    Nat :=
  ec24948_3334_1_199 (nat_lit 1)

theorem ec24948_3334_1_286 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_3334_1_165) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_3334_1_165 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 673028) ec24948_3334_1_165 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 673028) ec24948_3334_1_165

@[reducible] noncomputable def ec24948_3334_1_290 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_246

@[reducible] noncomputable def ec24948_3334_1_291 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_258

@[reducible] noncomputable def ec24948_3334_1_298 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_258

@[reducible] noncomputable def ec24948_3334_1_299 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_246

@[reducible] noncomputable def ec24948_3334_1_306 :
    Nat :=
  ec24948_3334_1_194 ec24948_3334_1_54

@[reducible] noncomputable def ec24948_3334_1_310 :
    Nat :=
  ec24948_3334_1_201 ec24948_3334_1_54

@[reducible] noncomputable def ec24948_3334_1_311 :
    Nat :=
  ec24948_3334_1_197 ec24948_3334_1_65

@[reducible] noncomputable def ec24948_3334_1_314 :
    Nat :=
  Nat.mul (nat_lit 20493) ec24948_3334_1_281

@[reducible] noncomputable def ec24948_3334_1_315 :
    Nat :=
  ec24948_3334_1_290 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_318 :
    Nat :=
  Nat.mul (nat_lit 155457) ec24948_3334_1_240

@[reducible] noncomputable def ec24948_3334_1_320 :
    Nat :=
  Nat.mul (nat_lit 5865) ec24948_3334_1_262

@[reducible] noncomputable def ec24948_3334_1_321 :
    Nat :=
  ec24948_3334_1_205 ec24948_3334_1_66

@[reducible] noncomputable def ec24948_3334_1_323 :
    Nat :=
  ec24948_3334_1_210 ec24948_3334_1_65

@[reducible] noncomputable def ec24948_3334_1_327 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_3334_1_255

@[reducible] noncomputable def ec24948_3334_1_328 :
    Nat :=
  Nat.mul (nat_lit 155457) ec24948_3334_1_243

@[reducible] noncomputable def ec24948_3334_1_330 :
    Nat :=
  ec24948_3334_1_204 ec24948_3334_1_23

@[reducible] noncomputable def ec24948_3334_1_332 :
    Nat :=
  ec24948_3334_1_220 ec24948_3334_1_13

@[reducible] noncomputable def ec24948_3334_1_333 :
    Nat :=
  ec24948_3334_1_213 ec24948_3334_1_23

@[reducible] noncomputable def ec24948_3334_1_336 :
    Nat :=
  ec24948_3334_1_299 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_337 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_3334_1_251

@[reducible] noncomputable def ec24948_3334_1_342 :
    Nat :=
  ec24948_3334_1_200 ec24948_3334_1_13

@[reducible] noncomputable def ec24948_3334_1_353 :
    Nat :=
  ec24948_3334_1_199 ec24948_3334_1_66

@[reducible] noncomputable def ec24948_3334_1_354 :
    Nat :=
  ec24948_3334_1_291 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_355 :
    Nat :=
  ec24948_3334_1_298 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_356 :
    Nat :=
  Nat.mul (nat_lit 5865) ec24948_3334_1_238

@[reducible] noncomputable def ec24948_3334_1_358 :
    Nat → Nat :=
  Nat.add ec24948_3334_1_356

@[reducible] noncomputable def ec24948_3334_1_376 :
    Nat :=
  ec24948_3334_1_291 ec24948_3334_1_42

@[reducible] noncomputable def ec24948_3334_1_377 :
    Nat :=
  ec24948_3334_1_200 ec24948_3334_1_114

@[reducible] noncomputable def ec24948_3334_1_379 :
    Nat :=
  ec24948_3334_1_205 ec24948_3334_1_113

@[reducible] noncomputable def ec24948_3334_1_380 :
    Nat :=
  ec24948_3334_1_299 ec24948_3334_1_44

@[reducible] noncomputable def ec24948_3334_1_381 :
    Nat :=
  Nat.mul (nat_lit 6400) ec24948_3334_1_310

@[reducible] noncomputable def ec24948_3334_1_383 :
    Nat :=
  ec24948_3334_1_213 ec24948_3334_1_102

@[reducible] noncomputable def ec24948_3334_1_388 :
    Nat :=
  ec24948_3334_1_194 ec24948_3334_1_115

@[reducible] noncomputable def ec24948_3334_1_390 :
    Nat :=
  ec24948_3334_1_210 ec24948_3334_1_104

@[reducible] noncomputable def ec24948_3334_1_392 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_330

@[reducible] noncomputable def ec24948_3334_1_393 :
    Nat :=
  ec24948_3334_1_290 ec24948_3334_1_44

@[reducible] noncomputable def ec24948_3334_1_397 :
    Nat :=
  Nat.mul (nat_lit 594) ec24948_3334_1_333

@[reducible] noncomputable def ec24948_3334_1_400 :
    Nat :=
  Nat.mul (nat_lit 20493) ec24948_3334_1_336

@[reducible] noncomputable def ec24948_3334_1_401 :
    Nat :=
  ec24948_3334_1_201 ec24948_3334_1_115

@[reducible] noncomputable def ec24948_3334_1_403 :
    Nat :=
  ec24948_3334_1_298 ec24948_3334_1_42

@[reducible] noncomputable def ec24948_3334_1_406 :
    Nat :=
  ec24948_3334_1_199 ec24948_3334_1_113

@[reducible] noncomputable def ec24948_3334_1_408 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_3334_1_354

@[reducible] noncomputable def ec24948_3334_1_412 :
    Nat :=
  ec24948_3334_1_197 ec24948_3334_1_104

@[reducible] noncomputable def ec24948_3334_1_414 :
    Nat :=
  ec24948_3334_1_204 ec24948_3334_1_102

@[reducible] noncomputable def ec24948_3334_1_415 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_3334_1_336

@[reducible] noncomputable def ec24948_3334_1_416 :
    Nat :=
  Nat.mul (nat_lit 5865) ec24948_3334_1_354

@[reducible] noncomputable def ec24948_3334_1_417 :
    Nat :=
  ec24948_3334_1_220 ec24948_3334_1_114

@[reducible] noncomputable def ec24948_3334_1_418 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_3334_1_332

@[reducible] noncomputable def ec24948_3334_1_425 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_3334_1_390

@[reducible] noncomputable def ec24948_3334_1_432 :
    Nat :=
  Nat.mul (nat_lit 12800) ec24948_3334_1_379

@[reducible] noncomputable def ec24948_3334_1_433 :
    Nat :=
  ec24948_3334_1_290 ec24948_3334_1_112

@[reducible] noncomputable def ec24948_3334_1_435 :
    Nat :=
  ec24948_3334_1_299 ec24948_3334_1_112

@[reducible] noncomputable def ec24948_3334_1_438 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_412

@[reducible] noncomputable def ec24948_3334_1_439 :
    Nat :=
  ec24948_3334_1_298 ec24948_3334_1_108

@[reducible] noncomputable def ec24948_3334_1_440 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_3334_1_406

@[reducible] noncomputable def ec24948_3334_1_442 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_3334_1_414

@[reducible] noncomputable def ec24948_3334_1_445 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_3334_1_417

@[reducible] noncomputable def ec24948_3334_1_448 :
    Nat :=
  Nat.mul (nat_lit 6400) ec24948_3334_1_388

@[reducible] noncomputable def ec24948_3334_1_451 :
    Nat :=
  ec24948_3334_1_291 ec24948_3334_1_108

@[reducible] noncomputable def ec24948_3334_1_460 :
    Nat :=
  ec24948_3334_1_299 ec24948_3334_1_185

@[reducible] noncomputable def ec24948_3334_1_465 :
    Nat :=
  ec24948_3334_1_290 ec24948_3334_1_185

@[reducible] noncomputable def ec24948_3334_1_467 :
    Nat :=
  Nat.mul (nat_lit 1280) ec24948_3334_1_433

@[reducible] noncomputable def ec24948_3334_1_481 :
    Nat :=
  ec24948_3334_1_298 ec24948_3334_1_171

@[reducible] noncomputable def ec24948_3334_1_482 :
    Nat :=
  ec24948_3334_1_291 ec24948_3334_1_171

@[reducible] noncomputable def ec24948_3334_1_483 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_3334_1_439

@[reducible] noncomputable def ec24948_3334_1_497 :
    Nat :=
  Nat.mul (nat_lit 50) ec24948_3334_1_481

@[reducible] noncomputable def ec24948_3334_1_498 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_465

@[reducible] noncomputable def ec24948_3334_1_507 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_3334_1_460

@[reducible] noncomputable def ec24948_3334_1_547 :
    Nat :=
  Nat.add ec24948_3334_1_342 ec24948_3334_1_417

@[reducible] noncomputable def ec24948_3334_1_549 :
    Nat :=
  Nat.add ec24948_3334_1_337 ec24948_3334_1_392

@[reducible] noncomputable def ec24948_3334_1_552 :
    Nat :=
  ec24948_3334_1_358 ec24948_3334_1_418

@[reducible] noncomputable def ec24948_3334_1_558 :
    Nat :=
  Nat.add ec24948_3334_1_318 ec24948_3334_1_381

@[reducible] noncomputable def ec24948_3334_1_566 :
    Nat :=
  Nat.add ec24948_3334_1_377 ec24948_3334_1_332

@[reducible] noncomputable def ec24948_3334_1_567 :
    Nat :=
  Nat.add ec24948_3334_1_306 ec24948_3334_1_401

@[reducible] noncomputable def ec24948_3334_1_570 :
    Nat :=
  Nat.add ec24948_3334_1_388 ec24948_3334_1_306

@[reducible] noncomputable def ec24948_3334_1_573 :
    Nat :=
  Nat.add ec24948_3334_1_425 ec24948_3334_1_311

@[reducible] noncomputable def ec24948_3334_1_575 :
    Nat :=
  Nat.add ec24948_3334_1_448 ec24948_3334_1_318

@[reducible] noncomputable def ec24948_3334_1_578 :
    Nat :=
  Nat.add ec24948_3334_1_440 ec24948_3334_1_321

@[reducible] noncomputable def ec24948_3334_1_581 :
    Nat :=
  Nat.add ec24948_3334_1_327 ec24948_3334_1_438

@[reducible] noncomputable def ec24948_3334_1_582 :
    Nat :=
  ec24948_3334_1_358 ec24948_3334_1_445

@[reducible] noncomputable def ec24948_3334_1_583 :
    Nat :=
  Nat.add ec24948_3334_1_314 ec24948_3334_1_432

@[reducible] noncomputable def ec24948_3334_1_587 :
    Nat :=
  ec24948_3334_1_71 ec24948_3334_1_567

@[reducible] noncomputable def ec24948_3334_1_588 :
    Nat :=
  ec24948_3334_1_27 ec24948_3334_1_566

@[reducible] noncomputable def ec24948_3334_1_589 :
    Nat :=
  ec24948_3334_1_27 ec24948_3334_1_547

@[reducible] noncomputable def ec24948_3334_1_591 :
    Nat :=
  ec24948_3334_1_71 ec24948_3334_1_570

@[reducible] noncomputable def ec24948_3334_1_592 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec24948_3334_1_549

@[reducible] noncomputable def ec24948_3334_1_601 :
    Nat :=
  Nat.add ec24948_3334_1_397 ec24948_3334_1_442

@[reducible] noncomputable def ec24948_3334_1_606 :
    Nat :=
  ec24948_3334_1_17 ec24948_3334_1_583

@[reducible] noncomputable def ec24948_3334_1_607 :
    Nat :=
  ec24948_3334_1_7 ec24948_3334_1_573

@[reducible] noncomputable def ec24948_3334_1_608 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec24948_3334_1_581

@[reducible] noncomputable def ec24948_3334_1_610 :
    Nat :=
  ec24948_3334_1_46 ec24948_3334_1_578

@[reducible] noncomputable def ec24948_3334_1_613 :
    Nat :=
  Nat.add ec24948_3334_1_400 ec24948_3334_1_467

@[reducible] noncomputable def ec24948_3334_1_617 :
    Nat :=
  Nat.add ec24948_3334_1_416 ec24948_3334_1_483

@[reducible] noncomputable def ec24948_3334_1_629 :
    Nat :=
  ec24948_3334_1_7 ec24948_3334_1_601

@[reducible] noncomputable def ec24948_3334_1_631 :
    Nat :=
  Nat.add ec24948_3334_1_408 ec24948_3334_1_497

@[reducible] noncomputable def ec24948_3334_1_639 :
    Nat :=
  Nat.add ec24948_3334_1_415 ec24948_3334_1_498

@[reducible] noncomputable def ec24948_3334_1_642 :
    Nat :=
  Nat.add ec24948_3334_1_451 ec24948_3334_1_482

@[reducible] noncomputable def ec24948_3334_1_647 :
    Nat :=
  ec24948_3334_1_7 ec24948_3334_1_613

@[reducible] noncomputable def ec24948_3334_1_654 :
    Nat :=
  ec24948_3334_1_72 ec24948_3334_1_617

@[reducible] noncomputable def ec24948_3334_1_664 :
    Nat :=
  Nat.add ec24948_3334_1_507 ec24948_3334_1_435

@[reducible] noncomputable def ec24948_3334_1_667 :
    Nat :=
  ec24948_3334_1_27 ec24948_3334_1_631

@[reducible] noncomputable def ec24948_3334_1_670 :
    Nat :=
  ec24948_3334_1_46 ec24948_3334_1_639

@[reducible] noncomputable def ec24948_3334_1_774 :
    Nat :=
  Nat.add ec24948_3334_1_642 ec24948_3334_1_403

@[reducible] noncomputable def ec24948_3334_1_788 :
    Nat :=
  Nat.add ec24948_3334_1_664 ec24948_3334_1_393

@[reducible] noncomputable def ec24948_3334_1_793 :
    Nat :=
  ec24948_3334_1_46 ec24948_3334_1_774

@[reducible] noncomputable def ec24948_3334_1_805 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec24948_3334_1_788

@[reducible] noncomputable def ec24948_3334_1_1111 :
    Nat :=
  Nat.add ec24948_3334_1_647 ec24948_3334_1_805

@[reducible] noncomputable def ec24948_3334_1_1116 :
    Nat :=
  Nat.add ec24948_3334_1_667 ec24948_3334_1_793

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_GainBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain costs are controlled

If finitely many charts and their Jacobians are represented by field elements
on the smaller internal field, the gain cost computed there is controlled after
pulling to the bigger internal field where the arithmetic limit is formed.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

namespace Limit

variable {C : Type*} {M : ManySortedModel C} [M.Basic]
variable {N : Fam C} [∀ c, Field (N c)] [∀ c, NumberField (N c)] [M.NumberFieldTheory N]
variable {E : Type} [Field E] {H : M.R} {φ : E →+* M.ty N} (ℓ : Limit H φ)
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
variable [Embeds F N] [M.NFHom F N] (σ : M.Hom F N)

lemma ctrl_pull_hit {x} (h : ∃ z, φ z = σ x) :
    Controlled ℓ.scl (σ.pull (M.hit x)) := by
  refine (ℓ.ctrl_pull_logAbs σ h).abs.of_le ?_ ?_
  · rw [← σ.pull_zero]
    exact σ.pull_mono (M.hit_nonneg x)
  · rw [← σ.pull_abs]
    exact σ.pull_mono (M.hit_le_abs_logAbs x)

end Limit

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_GaloisAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

lemma finite_of_internal_injection [M.Basic] {α : Type} (i : α → M.N) (n : ℕ)
    (hi : Function.Injective i) (h : ∀ x, i x < n) : Finite α := by
  choose j hj using fun x => M.exists_natCast_of_le (h x).le
  have hj' (x) : j x < n := by
    simpa only [hj, Nat.cast_lt] using h x
  exact Finite.of_injective (fun x => (⟨j x, hj' x⟩ : Fin n)) fun _ _ e =>
    hi (by rw [hj, hj]; exact congrArg Nat.cast (congrArg Fin.val e))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_15 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) N ec_h2 :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C N ec_h2 ec_h3

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_17 :
    ∀ (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c))))) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_22 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c))))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{u} C N ec_h2 ec_h3

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_24 :
    (C : Type u) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) ↦ ec23990_3402_1_0.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_25 :
    ∀ (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) F ec_h0 :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_26 :
    (C : Type u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_5.{u} C)) A :=
  fun (C : Type u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_5.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_27 :
    Monoid.{0} Rat :=
  @Semiring.toMonoid.{0} Rat ec23990_3402_1_6

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_28 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_5.{u} C)) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @ec23990_3402_1_26.{u} C N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_29 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 456884355152711472733328050) (instOfNatNat (nat_lit 456884355152711472733328050)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_30 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_31 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 67074345622188335617153626) (instOfNatNat (nat_lit 67074345622188335617153626)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_32 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_5.{u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @ec23990_3402_1_16.{u} C N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_33 :
    (C : Type u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.hom.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) fun (c : C) ↦ Rat.instField

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_34 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_35 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 42888608794655816846556885) (instOfNatNat (nat_lit 42888608794655816846556885)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_36 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_37 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.hom.{u} C F ec_h0 N ec_h2 ec_h4

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_38 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → C → Type :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_39 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ ec23990_3402_1_9.{u} C N (ec23990_3402_1_5.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_40 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_0.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_41 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_39.{u} C N) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_39.{u} C N) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_39.{u} C N) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_39.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_42 :
    NonAssocSemiring.{0} Rat :=
  @Semiring.toNonAssocSemiring.{0} Rat (@CommSemiring.toSemiring.{0} Rat ec23990_3402_1_18)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_43 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_39.{u} C N)) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_39.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_44 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Type 1 :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_45 :
    (C : Type u) → (N A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_39.{u} C N) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_39.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_46 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_5.{u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_16.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_47 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_5.{u} C)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_26.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_48 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_39.{u} C N) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_39.{u} C N)) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{u} C (ec23990_3402_1_39.{u} C N) N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_49 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_40.{u} C N ec_h2 ec_h3 (ec23990_3402_1_5.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_50 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_36.{u} C N ec_h2 ec_h3 (ec23990_3402_1_10.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_51 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ ec23990_3402_1_24.{u} C (ec23990_3402_1_39.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_52 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_36.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_53 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_54 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_55 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) (ec23990_3402_1_11.{u} C F N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_56 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_57 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_33.{u} C N ec_h2 (ec23990_3402_1_15.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_58 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) ↦ ec23990_3402_1_33.{u} C F ec_h0 (ec23990_3402_1_25.{u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_59 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_60 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_61 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_51.{u} C N) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_51.{u} C N) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_51.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_62 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_54.{u} C N ec_h2 ec_h3 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_63 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_36.{u} C N ec_h2 ec_h3 (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_64 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_60.{u} C N ec_h2 ec_h3 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_65 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_51.{u} C N) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_51.{u} C N) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_51.{u} C N) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_51.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_66 :
    (C : Type u) → (N A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_51.{u} C N) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_51.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_67 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_56.{u} C N ec_h2 ec_h3 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_68 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_53.{u} C N ec_h2 ec_h3 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_69 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_9.{u} C N (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_70 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_40.{u} C N ec_h2 ec_h3 (ec23990_3402_1_39.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_71 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_39.{u} C N) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_39.{u} C N) N (ec23990_3402_1_28.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_72 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_73 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_74 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_69.{u} C N ec_h2 ec_h3)) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_75 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_76 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_77 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_78 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C N B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_75.{u} C N ec_h2 ec_h3 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_79 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_69.{u} C N ec_h2 ec_h3)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_80 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_60.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_81 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_53.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_82 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_59.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_83 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_84 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_54.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_85 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_40.{u} C N ec_h2 ec_h3 (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_86 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} Rat Rat.semiring) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c))))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @Rat.castHom.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_22.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_87 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_9.{u} C N (ec23990_3402_1_69.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_88 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_36.{u} C N ec_h2 ec_h3 (ec23990_3402_1_52.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_89 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_57.{u} C N ec_h2 ec_h3) (ec23990_3402_1_23.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_90 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_0.{u} C (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_5.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_91 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_92 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_93 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_94 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_85.{u} C N ec_h2 ec_h3)) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_85.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_95 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_85.{u} C N ec_h2 ec_h3)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_85.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_85.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_96 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{u} C (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_97 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C N B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_91.{u} C N ec_h2 ec_h3 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_98 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_99 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_92.{u} C N ec_h2 ec_h3 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_100 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C N N) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_97.{u} C N ec_h2 ec_h3 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_101 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_9.{u} C N (ec23990_3402_1_85.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_102 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_82.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_103 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_104 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_105 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) A :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_106 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C N (ec23990_3402_1_10.{u} C N)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) (ec23990_3402_1_10.{u} C N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_97.{u} C N ec_h2 ec_h3 (ec23990_3402_1_10.{u} C N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_107 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_85.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_85.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{u} C (ec23990_3402_1_85.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_108 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_85.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_85.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_107.{u} C N ec_h2 ec_h3 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_109 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_40.{u} C N ec_h2 ec_h3 (ec23990_3402_1_85.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_110 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_111 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C N N) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_103.{u} C N ec_h2 ec_h3 N N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_112 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_113 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_40.{u} C N ec_h2 ec_h3 (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_114 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → One.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @AddMonoidWithOne.toOne.{0} (ec23990_3402_1_4.{u} C N c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (ec23990_3402_1_4.{u} C N c) (@Ring.toAddGroupWithOne.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_115 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Mul.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @Distrib.toMul.{0} (ec23990_3402_1_4.{u} C N c) (@instDistribOfSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_116 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_47.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_117 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Zero.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @MulZeroClass.toZero.{0} (ec23990_3402_1_4.{u} C N c) (@instMulZeroClassOfSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_118 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C (ec23990_3402_1_7.{u} C N (ec23990_3402_1_10.{u} C N)) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) (ec23990_3402_1_7.{u} C N (ec23990_3402_1_10.{u} C N)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_93.{u} C N ec_h2 ec_h3 (ec23990_3402_1_7.{u} C N (ec23990_3402_1_10.{u} C N))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_119 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Add.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @Distrib.toAdd.{0} (ec23990_3402_1_4.{u} C N c) (@instDistribOfSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_120 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_83.{u} C N ec_h2 ec_h3 N (ec23990_3402_1_47.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_121 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_103.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_122 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_105.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_123 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_124 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_125 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{u} C (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_126 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c))))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_127 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_85.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_85.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_107.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_128 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_124.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_129 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_77.{u} C N ec_h2 ec_h3 N (ec23990_3402_1_62.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_130 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_9.{u} C N (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_131 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_49.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_83.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_47.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_132 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_24.{u} C (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_133 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_134 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{u} C (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_135 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) B :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_136 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_137 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_138 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_139 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_125.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_140 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_141 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_134.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_142 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_13.{u} C F (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_143 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_40.{u} C N ec_h2 ec_h3 (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_144 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_140.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_145 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_142.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_142.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_142.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_142.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_146 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_143.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_143.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{u} C (ec23990_3402_1_143.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_147 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_142.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_142.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_142.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_148 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_134.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_149 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_136.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_150 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_76.{u} C N ec_h2 ec_h3 N (@ec23990_3402_1_48.{u} C N (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_28.{u} C N))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_151 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_135.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_152 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_40.{u} C N ec_h2 ec_h3 (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_153 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_99.{u} C N ec_h2 ec_h3 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_154 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_13.{u} C F (ec23990_3402_1_143.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_155 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_156 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_157 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_158 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_159 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_160 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_161 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_143.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) F (ec23990_3402_1_143.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_146.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_162 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_125.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_163 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_13.{u} C F (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_164 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C F N) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_156.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_165 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M] (n : Nat), @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n) → Finite.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_21.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_166 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_167 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_168 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_169 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_156.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_170 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_155.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_171 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) B (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_134.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_172 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) F (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_160.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_173 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_105.{u} C N ec_h2 ec_h3 N (@ec23990_3402_1_94.{u} C N ec_h2 ec_h3 N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_174 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_167.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_175 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_168.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_176 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_99.{u} C N ec_h2 ec_h3 (@ec23990_3402_1_74.{u} C N ec_h2 ec_h3 N N (ec23990_3402_1_62.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_177 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3], (@Exists.{1} Nat fun (n : Nat) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_178 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_133.{u} C N ec_h2 ec_h3 (@ec23990_3402_1_94.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_179 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{u} C (ec23990_3402_1_90.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@ec23990_3402_1_26.{u} C (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_180 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_67.{u} C N ec_h2 ec_h3 ec23990_3402_1_34 fun (c : C) ↦ @OfNat.ofNat.{0} (ec23990_3402_1_4.{u} C N c) (nat_lit 1) (@One.toOfNat1.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_114.{u} C N ec_h2 c))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_181 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_67.{u} C N ec_h2 ec_h3 (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat.{0} (ec23990_3402_1_4.{u} C N c) (nat_lit 0) (@Zero.toOfNat0.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_117.{u} C N ec_h2 c))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_182 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_78.{u} C N ec_h2 ec_h3 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{u} C) (ec23990_3402_1_73.{u} C N ec_h2 ec_h3 (ec23990_3402_1_7.{u} C N (@OAI.NumberTheory.EffectiveVojta.Fam.real.{u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 595495112736654585685582174) (instOfNatNat (nat_lit 595495112736654585685582174)))) fun (x : C) ↦ @OAI.NumberTheory.Transcendence.Arith.height.{0} (ec23990_3402_1_4.{u} C N x) (ec_h2 x) (ec23990_3402_1_22.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_183 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_139.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N (ec23990_3402_1_112.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_184 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_138.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (@ec23990_3402_1_124.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_185 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_122.{u} C N ec_h2 ec_h3 (ec23990_3402_1_108.{u} C N ec_h2 ec_h3 (ec23990_3402_1_84.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_186 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) F :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_155.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_143.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_187 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → One.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @InvOneClass.toOne.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@DivInvOneMonoid.toInvOneClass.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@DivisionMonoid.toDivInvOneMonoid.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@Group.toDivisionMonoid.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@AlgEquiv.aut.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec_h3 c)))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_188 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → Inv.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @InvOneClass.toInv.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@DivInvOneMonoid.toInvOneClass.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@DivisionMonoid.toDivInvOneMonoid.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@Group.toDivisionMonoid.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@AlgEquiv.aut.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec_h3 c)))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_189 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_133.{u} C N ec_h2 ec_h3 (ec23990_3402_1_127.{u} C N ec_h2 ec_h3 (ec23990_3402_1_84.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_190 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_122.{u} C N ec_h2 ec_h3 (ec23990_3402_1_108.{u} C N ec_h2 ec_h3 (ec23990_3402_1_131.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_191 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → Mul.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @MulOne.toMul.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@MulOneClass.toMulOne.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@Monoid.toMulOneClass.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@DivInvMonoid.toMonoid.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@Group.toDivInvMonoid.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@AlgEquiv.aut.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec_h3 c))))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_192 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @OfNat.ofNat.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (nat_lit 1) (@One.toOfNat1.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_187.{u} C N ec_h2 ec_h3 c))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_193 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) N (ec23990_3402_1_113.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_162.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N (ec23990_3402_1_179.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_194 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_158.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N (@ec23990_3402_1_141.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_128.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_195 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) (ec23990_3402_1_10.{u} C N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_106.{u} C N ec_h2 ec_h3 (ec23990_3402_1_118.{u} C N ec_h2 ec_h3 ec23990_3402_1_30 fun (c : C) (a b : ec23990_3402_1_4.{u} C N c) ↦ @HMul.hMul.{0, 0, 0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (@instHMul.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_115.{u} C N ec_h2 c)) a b)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_196 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) (ec23990_3402_1_10.{u} C N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_106.{u} C N ec_h2 ec_h3 (ec23990_3402_1_118.{u} C N ec_h2 ec_h3 (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))) fun (c : C) (a b : ec23990_3402_1_4.{u} C N c) ↦ @HAdd.hAdd.{0, 0, 0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (@instHAdd.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_119.{u} C N ec_h2 c)) a b)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_197 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_170.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_161.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@ec23990_3402_1_124.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_198 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_56.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) ec23990_3402_1_34 (ec23990_3402_1_192.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_199 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c → ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c → ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (a b : ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) ↦ @HMul.hMul.{0, 0, 0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (@instHMul.{0} (ec23990_3402_1_38.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_191.{u} C N ec_h2 ec_h3 c)) a b

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_200 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_170.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_161.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@ec23990_3402_1_139.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_112.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_201 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c))))) → ec23990_3402_1_2.{u} C F c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) (f : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))) (x : ec23990_3402_1_2.{u} C F c) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))) (ec23990_3402_1_2.{u} C F c) (fun (x : ec23990_3402_1_2.{u} C F c) ↦ ec23990_3402_1_4.{u} C N c) (@RingHom.instFunLike.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))) f x

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_202 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_8.{u} C c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_8.{u} C c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Field.toSemifield.{0} (ec23990_3402_1_8.{u} C c) Rat.instField)))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c))))) → ec23990_3402_1_8.{u} C c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) (f : @RingHom.{0, 0} (ec23990_3402_1_8.{u} C c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_8.{u} C c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Field.toSemifield.{0} (ec23990_3402_1_8.{u} C c) Rat.instField)))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))) (x : ec23990_3402_1_8.{u} C c) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (ec23990_3402_1_8.{u} C c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_8.{u} C c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Field.toSemifield.{0} (ec23990_3402_1_8.{u} C c) Rat.instField)))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))) (ec23990_3402_1_8.{u} C c) (fun (x : ec23990_3402_1_8.{u} C c) ↦ ec23990_3402_1_4.{u} C N c) (@RingHom.instFunLike.{0, 0} (ec23990_3402_1_8.{u} C c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_8.{u} C c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Field.toSemifield.{0} (ec23990_3402_1_8.{u} C c) Rat.instField)))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))))) f x

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_203 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) (ec23990_3402_1_52.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_82.{u} C N ec_h2 ec_h3 (ec23990_3402_1_52.{u} C N ec_h2 ec_h3) (ec23990_3402_1_56.{u} C N ec_h2 ec_h3 (ec23990_3402_1_88.{u} C N ec_h2 ec_h3) ec23990_3402_1_30 (ec23990_3402_1_199.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_204 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_52.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_135.{u} C N ec_h2 ec_h3 (ec23990_3402_1_52.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_88.{u} C N ec_h2 ec_h3) ec23990_3402_1_30 (ec23990_3402_1_199.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_205 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_169.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) (@ec23990_3402_1_155.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@ec23990_3402_1_146.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) F (@ec23990_3402_1_162.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_179.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_206 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_11.{u} C F N) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_156.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) (ec23990_3402_1_11.{u} C F N) (ec23990_3402_1_157.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_55.{u} C F ec_h0 N ec_h2 ec_h4) ec23990_3402_1_29 (ec23990_3402_1_201.{u} C F ec_h0 N ec_h2))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_207 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_109.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_151.{u} C N ec_h2 ec_h3 (ec23990_3402_1_204.{u} C N ec_h2 ec_h3 (ec23990_3402_1_133.{u} C N ec_h2 ec_h3 (ec23990_3402_1_127.{u} C N ec_h2 ec_h3 (ec23990_3402_1_131.{u} C N ec_h2 ec_h3))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_208 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c)) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c)) → ec23990_3402_1_4.{u} C N c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c)) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c))) (x : ec23990_3402_1_4.{u} C N c) ↦ @DFunLike.coe.{1, 1, 1} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c)) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c))) (ec23990_3402_1_4.{u} C N c) (fun (x : ec23990_3402_1_4.{u} C N c) ↦ ec23990_3402_1_4.{u} C N c) (@AlgEquiv.instFunLike.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c)) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c))) g x

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_209 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_101.{u} C N ec_h2 ec_h3) (ec23990_3402_1_10.{u} C N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_121.{u} C N ec_h2 ec_h3 (ec23990_3402_1_10.{u} C N) (ec23990_3402_1_104.{u} C N ec_h2 ec_h3 (ec23990_3402_1_50.{u} C N ec_h2 ec_h3) ec23990_3402_1_31 (ec23990_3402_1_208.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_210 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_49.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @ec23990_3402_1_59.{u} C N ec_h2 ec_h3 N N (@ec23990_3402_1_82.{u} C N ec_h2 ec_h3 (ec23990_3402_1_10.{u} C N) (ec23990_3402_1_56.{u} C N ec_h2 ec_h3 (ec23990_3402_1_50.{u} C N ec_h2 ec_h3) ec23990_3402_1_31 (ec23990_3402_1_208.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_116.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_211 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_100.{u} C N ec_h2 ec_h3 (@ec23990_3402_1_91.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_10.{u} C N) (ec23990_3402_1_93.{u} C N ec_h2 ec_h3 (ec23990_3402_1_50.{u} C N ec_h2 ec_h3) ec23990_3402_1_31 (ec23990_3402_1_208.{u} C N ec_h2 ec_h3)) (@ec23990_3402_1_92.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@ec23990_3402_1_74.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) N (ec23990_3402_1_120.{u} C N ec_h2 ec_h3))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_212 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_211.{u} C N ec_h2 ec_h3 (ec23990_3402_1_153.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_213 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_87.{u} C N ec_h2 ec_h3) N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_211.{u} C N ec_h2 ec_h3 (ec23990_3402_1_176.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_214 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_46.{u} C N ec_h2 ec_h3 (ec23990_3402_1_64.{u} C N ec_h2 ec_h3 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_69.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{u} C) (ec23990_3402_1_182.{u} C N ec_h2 ec_h3 (@ec23990_3402_1_78.{u} C N ec_h2 ec_h3 N (@ec23990_3402_1_75.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_10.{u} C N) (ec23990_3402_1_73.{u} C N ec_h2 ec_h3 (ec23990_3402_1_50.{u} C N ec_h2 ec_h3) ec23990_3402_1_31 (ec23990_3402_1_208.{u} C N ec_h2 ec_h3)) (@ec23990_3402_1_77.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_120.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_129.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_182.{u} C N ec_h2 ec_h3 (ec23990_3402_1_129.{u} C N ec_h2 ec_h3))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_215 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{u} C (ec23990_3402_1_214.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_216 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @ec23990_3402_1_168.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F N (@ec23990_3402_1_168.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) (ec23990_3402_1_11.{u} C F N) (ec23990_3402_1_166.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_55.{u} C F ec_h0 N ec_h2 ec_h4) ec23990_3402_1_29 (ec23990_3402_1_201.{u} C F ec_h0 N ec_h2)) (@ec23990_3402_1_175.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) (@ec23990_3402_1_167.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@ec23990_3402_1_160.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) F (@ec23990_3402_1_171.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_193.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)))) (ec23990_3402_1_174.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_172.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@ec23990_3402_1_148.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_183.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)))))) (@ec23990_3402_1_167.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_217 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_32.{u} C N (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff.{u} C (ec23990_3402_1_39.{u} C N) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_39.{u} C N) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3) N (@ec23990_3402_1_72.{u} C N ec_h2 ec_h3 N N (@ec23990_3402_1_72.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_10.{u} C N) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_70.{u} C N ec_h2 ec_h3) (ec23990_3402_1_50.{u} C N ec_h2 ec_h3) ec23990_3402_1_31 (ec23990_3402_1_208.{u} C N ec_h2 ec_h3)) (@ec23990_3402_1_76.{u} C N ec_h2 ec_h3 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@ec23990_3402_1_43.{u} C N (ec23990_3402_1_21.{u} C N ec_h2 ec_h3)))) (ec23990_3402_1_150.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_150.{u} C N ec_h2 ec_h3))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{u} C (ec23990_3402_1_39.{u} C N) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_51.{u} C N) N (@ec23990_3402_1_65.{u} C N (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) N (@ec23990_3402_1_65.{u} C N (ec23990_3402_1_57.{u} C N ec_h2 ec_h3) (ec23990_3402_1_23.{u} C N) (ec23990_3402_1_66.{u} C N (ec23990_3402_1_89.{u} C N ec_h2 ec_h3) ec23990_3402_1_29 (ec23990_3402_1_202.{u} C N ec_h2)) (ec23990_3402_1_66.{u} C N (ec23990_3402_1_57.{u} C N ec_h2 ec_h3) ec23990_3402_1_35 (ec23990_3402_1_86.{u} C N ec_h2 ec_h3))) (@ec23990_3402_1_61.{u} C N (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (@ec23990_3402_1_43.{u} C N (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)))) (@ec23990_3402_1_61.{u} C N N (@ec23990_3402_1_48.{u} C N (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (ec23990_3402_1_28.{u} C N))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_218 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{u} C (ec23990_3402_1_217.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_219 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.Generic.cons.{u} C (ec23990_3402_1_218.{u} C N ec_h2 ec_h3) (ec23990_3402_1_177.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_220 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.Generic.cons.{u} C (ec23990_3402_1_215.{u} C N ec_h2 ec_h3) (ec23990_3402_1_219.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_221 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{u} C (ec23990_3402_1_5.{u} C) (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_96.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_110.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@ec23990_3402_1_123.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_143.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_154.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) N (@ec23990_3402_1_156.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N N (@ec23990_3402_1_169.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_10.{u} C N) (ec23990_3402_1_157.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_50.{u} C N ec_h2 ec_h3) ec23990_3402_1_31 (ec23990_3402_1_208.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_200.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_164.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_206.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_205.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_197.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))) (ec23990_3402_1_186.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))) (ec23990_3402_1_164.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_206.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_205.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@ec23990_3402_1_169.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@ec23990_3402_1_169.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_52.{u} C N ec_h2 ec_h3) (ec23990_3402_1_157.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_88.{u} C N ec_h2 ec_h3) ec23990_3402_1_30 (ec23990_3402_1_199.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_200.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_197.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)))) (ec23990_3402_1_186.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)))))) (ec23990_3402_1_96.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_110.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@ec23990_3402_1_123.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_132.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) N (@ec23990_3402_1_140.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F N (@ec23990_3402_1_140.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) (ec23990_3402_1_11.{u} C F N) (ec23990_3402_1_137.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_55.{u} C F ec_h0 N ec_h2 ec_h4) ec23990_3402_1_29 (ec23990_3402_1_201.{u} C F ec_h0 N ec_h2)) (@ec23990_3402_1_140.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) (@ec23990_3402_1_138.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@ec23990_3402_1_162.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (ec23990_3402_1_179.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))) (@ec23990_3402_1_138.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@ec23990_3402_1_139.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (ec23990_3402_1_112.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))))) (@ec23990_3402_1_144.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F (@ec23990_3402_1_140.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_58.{u} C F ec_h0 ec_h1) (ec23990_3402_1_20.{u} C F) (ec23990_3402_1_137.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_58.{u} C F ec_h0 ec_h1) (ec23990_3402_1_20.{u} C F)) ec23990_3402_1_29 fun (c : C) (f : @RingHom.{0, 0} (ec23990_3402_1_8.{u} C c) (ec23990_3402_1_2.{u} C F c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_8.{u} C c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Field.toSemifield.{0} (ec23990_3402_1_8.{u} C c) Rat.instField)))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c)))))) (x : ec23990_3402_1_8.{u} C c) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (ec23990_3402_1_8.{u} C c) (ec23990_3402_1_2.{u} C F c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_8.{u} C c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Field.toSemifield.{0} (ec23990_3402_1_8.{u} C c) Rat.instField)))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c)))))) (ec23990_3402_1_8.{u} C c) (fun (x : ec23990_3402_1_8.{u} C c) ↦ ec23990_3402_1_2.{u} C F c) (@RingHom.instFunLike.{0, 0} (ec23990_3402_1_8.{u} C c) (ec23990_3402_1_2.{u} C F c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_8.{u} C c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_8.{u} C c) (@Field.toSemifield.{0} (ec23990_3402_1_8.{u} C c) Rat.instField)))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c)))))) f x) (ec23990_3402_1_137.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_58.{u} C F ec_h0 ec_h1) ec23990_3402_1_35 fun (c : C) ↦ @Rat.castHom.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toDivisionRing.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c)) (ec23990_3402_1_17.{u} C F ec_h0 ec_h1 c))) (ec23990_3402_1_184.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))) (@ec23990_3402_1_144.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N (@ec23990_3402_1_140.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_57.{u} C N ec_h2 ec_h3) (ec23990_3402_1_23.{u} C N) (ec23990_3402_1_137.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_89.{u} C N ec_h2 ec_h3) ec23990_3402_1_29 (ec23990_3402_1_202.{u} C N ec_h2)) (ec23990_3402_1_137.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_57.{u} C N ec_h2 ec_h3) ec23990_3402_1_35 (ec23990_3402_1_86.{u} C N ec_h2 ec_h3))) (ec23990_3402_1_184.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))))) (ec23990_3402_1_110.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (@ec23990_3402_1_123.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{u} C (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_163.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) N (@ec23990_3402_1_168.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N N (@ec23990_3402_1_175.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_10.{u} C N) (ec23990_3402_1_166.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_50.{u} C N ec_h2 ec_h3) ec23990_3402_1_31 (ec23990_3402_1_208.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_174.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_172.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_149.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)))) (ec23990_3402_1_216.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_216.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) N (@ec23990_3402_1_159.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N N (@ec23990_3402_1_159.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_10.{u} C N) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_152.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_50.{u} C N ec_h2 ec_h3) ec23990_3402_1_31 (ec23990_3402_1_208.{u} C N ec_h2 ec_h3)) (@ec23990_3402_1_158.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_149.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))) (ec23990_3402_1_194.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_194.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{u} C (ec23990_3402_1_130.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{u} C (ec23990_3402_1_142.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) N (@ec23990_3402_1_145.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F N (@ec23990_3402_1_145.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) (ec23990_3402_1_11.{u} C F N) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{u} C (ec23990_3402_1_142.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_55.{u} C F ec_h0 N ec_h2 ec_h4) ec23990_3402_1_29 (ec23990_3402_1_201.{u} C F ec_h0 N ec_h2)) (@ec23990_3402_1_145.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) (@ec23990_3402_1_147.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) (@ec23990_3402_1_171.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F (ec23990_3402_1_193.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))) (@ec23990_3402_1_147.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_21.{u} C N ec_h2 ec_h3) (@ec23990_3402_1_148.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F (ec23990_3402_1_183.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))))) (@ec23990_3402_1_147.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F (@ec23990_3402_1_136.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F))) (@ec23990_3402_1_147.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 N (@ec23990_3402_1_141.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 F (ec23990_3402_1_128.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4))))))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_222 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{u} C (ec23990_3402_1_221.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

end Galois

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end


