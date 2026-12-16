-- Prove2me | Definitions.hex_b6.hex_53.Def_OAIQ844VE312
-- name    : OAIQ844VE312
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:21:43.118109+00:00
-- url     : https://prove2.me/theorems/b653ed9c-9833-586b-aa99-e9f4a5163729
-- title:
--   Definitions bundle OAIQ844VE312 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 378 declarations of OpenAI's Lean: 300 definitions and 78 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_65`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_66`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_67`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_68`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_69`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_70`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_71`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_73`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_251`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_253`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_261`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_267`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_268` and 260 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HerbrandSearch_Computability`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HerbrandSearch/Computability.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Transfer_GaloisAction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GaloisAction.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE297` and `OAIQ844VE298` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE329` and `OAIQ844VE330`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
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
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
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
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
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
import Mathlib.Order.Filter.Ultrafilter.Basic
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
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_66.hex_df.Def_OAIQ844VE297
import Definitions.hex_d2.hex_7b.Def_OAIQ844VE298

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Computability
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repEmbedding _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repWithBot _root_.OAI.NumberTheory.Transcendence.Effective.repWithTop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness and computability of the validity test

For fixed theory, query and clock the test is computable uniformly in the
numeric parameters and the stage cutoff.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

open OAI.NumberTheory.Transcendence.Effective
open Herbrand

/-! ## Effective operations on tests -/

/-! ## Computing ground terms -/

/-! ## Game and goals -/

@[reducible] noncomputable def ec49189_2943_1_65 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec49189_2943_1_61 OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_witness

attribute [local instance] OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
@[reducible] noncomputable def ec49189_2943_1_66 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Bool (fun (b : Bool) ↦ List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ ec49189_2943_1_52

@[reducible] noncomputable def ec49189_2943_1_67 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_62 ec49189_2943_1_10

@[reducible] noncomputable def ec49189_2943_1_68 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_65 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec49189_2943_1_69 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_67

@[reducible] noncomputable def ec49189_2943_1_70 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_68 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec49189_2943_1_71 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (α → List.{0} α → List.{0} α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (head : α) ↦ List.{0} α → List.{0} α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (List.{0} α) (fun (tail : List.{0} α) ↦ List.{0} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) fun (x : List.{0} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) (@List.cons.{0} α)

@[reducible] noncomputable def ec49189_2943_1_73 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec49189_2943_1_71 OAI.NumberTheory.Transcendence.Effective.can_list_cons.{0}

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

@[reducible] noncomputable def ec24948_5067_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_116

@[reducible] noncomputable def ec24948_5067_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_107

@[reducible] noncomputable def ec24948_5067_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_116

@[reducible] noncomputable def ec24948_5067_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_107

theorem ec24948_5067_1_149 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec24948_5067_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec24948_5067_1_109

@[reducible] noncomputable def ec24948_5067_1_150 :
    Nat :=
  ec24948_5067_1_129 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_158 :
    Nat :=
  ec24948_5067_1_137 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_165 :
    Nat :=
  ec24948_5067_1_143 (nat_lit 1)

theorem ec24948_5067_1_168 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec24948_5067_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec24948_5067_1_109

theorem ec24948_5067_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec24948_5067_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec24948_5067_1_109

@[reducible] noncomputable def ec24948_5067_1_174 :
    Nat :=
  ec24948_5067_1_144 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_155

@[reducible] noncomputable def ec24948_5067_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_167

@[reducible] noncomputable def ec24948_5067_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_167

@[reducible] noncomputable def ec24948_5067_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_152

@[reducible] noncomputable def ec24948_5067_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_152

@[reducible] noncomputable def ec24948_5067_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_155

@[reducible] noncomputable def ec24948_5067_1_194 :
    Nat :=
  ec24948_5067_1_181 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_195 :
    Nat :=
  ec24948_5067_1_183 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_197 :
    Nat :=
  ec24948_5067_1_137 ec24948_5067_1_3

@[reducible] noncomputable def ec24948_5067_1_201 :
    Nat :=
  ec24948_5067_1_178 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_207 :
    Nat :=
  ec24948_5067_1_129 ec24948_5067_1_8

@[reducible] noncomputable def ec24948_5067_1_208 :
    Nat :=
  ec24948_5067_1_179 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_209 :
    Nat :=
  ec24948_5067_1_144 ec24948_5067_1_3

@[reducible] noncomputable def ec24948_5067_1_217 :
    Nat :=
  ec24948_5067_1_143 ec24948_5067_1_8

@[reducible] noncomputable def ec24948_5067_1_218 :
    Nat :=
  ec24948_5067_1_182 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_220 :
    Nat :=
  Nat.mul (nat_lit 297) ec24948_5067_1_174

@[reducible] noncomputable def ec24948_5067_1_229 :
    Nat :=
  ec24948_5067_1_187 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_251 :
    Nat :=
  ec24948_5067_1_144 ec24948_5067_1_77

@[reducible] noncomputable def ec24948_5067_1_253 :
    Nat :=
  ec24948_5067_1_178 ec24948_5067_1_34

@[reducible] noncomputable def ec24948_5067_1_261 :
    Nat :=
  ec24948_5067_1_129 ec24948_5067_1_80

@[reducible] noncomputable def ec24948_5067_1_262 :
    Nat :=
  ec24948_5067_1_137 ec24948_5067_1_77

@[reducible] noncomputable def ec24948_5067_1_264 :
    Nat :=
  ec24948_5067_1_182 ec24948_5067_1_47

@[reducible] noncomputable def ec24948_5067_1_267 :
    Nat :=
  ec24948_5067_1_187 ec24948_5067_1_34

@[reducible] noncomputable def ec24948_5067_1_268 :
    Nat :=
  ec24948_5067_1_143 ec24948_5067_1_80

@[reducible] noncomputable def ec24948_5067_1_270 :
    Nat :=
  Nat.mul (nat_lit 297) ec24948_5067_1_194

@[reducible] noncomputable def ec24948_5067_1_272 :
    Nat :=
  Nat.mul (nat_lit 1485) ec24948_5067_1_195

@[reducible] noncomputable def ec24948_5067_1_273 :
    Nat :=
  ec24948_5067_1_181 ec24948_5067_1_17

@[reducible] noncomputable def ec24948_5067_1_277 :
    Nat :=
  ec24948_5067_1_183 ec24948_5067_1_47

@[reducible] noncomputable def ec24948_5067_1_278 :
    Nat :=
  Nat.mul (nat_lit 594) ec24948_5067_1_217

@[reducible] noncomputable def ec24948_5067_1_280 :
    Nat :=
  ec24948_5067_1_179 ec24948_5067_1_17

@[reducible] noncomputable def ec24948_5067_1_288 :
    Nat :=
  ec24948_5067_1_183 ec24948_5067_1_76

@[reducible] noncomputable def ec24948_5067_1_289 :
    Nat :=
  Nat.mul (nat_lit 2125) ec24948_5067_1_253

@[reducible] noncomputable def ec24948_5067_1_290 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_5067_1_261

@[reducible] noncomputable def ec24948_5067_1_291 :
    Nat :=
  Nat.mul (nat_lit 425) ec24948_5067_1_253

@[reducible] noncomputable def ec24948_5067_1_295 :
    Nat :=
  ec24948_5067_1_187 ec24948_5067_1_64

@[reducible] noncomputable def ec24948_5067_1_296 :
    Nat :=
  ec24948_5067_1_181 ec24948_5067_1_73

@[reducible] noncomputable def ec24948_5067_1_297 :
    Nat :=
  ec24948_5067_1_179 ec24948_5067_1_73

@[reducible] noncomputable def ec24948_5067_1_298 :
    Nat :=
  ec24948_5067_1_178 ec24948_5067_1_64

@[reducible] noncomputable def ec24948_5067_1_301 :
    Nat :=
  Nat.mul (nat_lit 128) ec24948_5067_1_262

@[reducible] noncomputable def ec24948_5067_1_302 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_5067_1_251

@[reducible] noncomputable def ec24948_5067_1_304 :
    Nat :=
  ec24948_5067_1_182 ec24948_5067_1_76

@[reducible] noncomputable def ec24948_5067_1_308 :
    Nat :=
  Nat.mul (nat_lit 64) ec24948_5067_1_304

@[reducible] noncomputable def ec24948_5067_1_313 :
    Nat :=
  ec24948_5067_1_183 ec24948_5067_1_110

@[reducible] noncomputable def ec24948_5067_1_314 :
    Nat :=
  ec24948_5067_1_187 ec24948_5067_1_103

@[reducible] noncomputable def ec24948_5067_1_315 :
    Nat :=
  ec24948_5067_1_181 ec24948_5067_1_99

@[reducible] noncomputable def ec24948_5067_1_316 :
    Nat :=
  ec24948_5067_1_179 ec24948_5067_1_99

@[reducible] noncomputable def ec24948_5067_1_317 :
    Nat :=
  ec24948_5067_1_182 ec24948_5067_1_110

@[reducible] noncomputable def ec24948_5067_1_319 :
    Nat :=
  Nat.mul (nat_lit 128) ec24948_5067_1_295

@[reducible] noncomputable def ec24948_5067_1_324 :
    Nat :=
  Nat.mul (nat_lit 128) ec24948_5067_1_297

@[reducible] noncomputable def ec24948_5067_1_325 :
    Nat :=
  ec24948_5067_1_178 ec24948_5067_1_103

@[reducible] noncomputable def ec24948_5067_1_327 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_5067_1_313

@[reducible] noncomputable def ec24948_5067_1_330 :
    Nat :=
  Nat.mul (nat_lit 1) ec24948_5067_1_315

@[reducible] noncomputable def ec24948_5067_1_335 :
    Nat :=
  Nat.mul (nat_lit 64) ec24948_5067_1_314

@[reducible] noncomputable def ec24948_5067_1_348 :
    Nat :=
  Nat.add ec24948_5067_1_165 ec24948_5067_1_207

@[reducible] noncomputable def ec24948_5067_1_352 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec24948_5067_1_348

@[reducible] noncomputable def ec24948_5067_1_371 :
    Nat :=
  Nat.add ec24948_5067_1_220 ec24948_5067_1_301

@[reducible] noncomputable def ec24948_5067_1_373 :
    Nat :=
  Nat.add ec24948_5067_1_302 ec24948_5067_1_197

@[reducible] noncomputable def ec24948_5067_1_384 :
    Nat :=
  Nat.add ec24948_5067_1_195 ec24948_5067_1_317

@[reducible] noncomputable def ec24948_5067_1_386 :
    Nat :=
  Nat.add ec24948_5067_1_194 ec24948_5067_1_316

@[reducible] noncomputable def ec24948_5067_1_387 :
    Nat :=
  Nat.add ec24948_5067_1_278 ec24948_5067_1_290

@[reducible] noncomputable def ec24948_5067_1_391 :
    Nat :=
  ec24948_5067_1_13 ec24948_5067_1_373

@[reducible] noncomputable def ec24948_5067_1_392 :
    Nat :=
  ec24948_5067_1_25 ec24948_5067_1_371

@[reducible] noncomputable def ec24948_5067_1_395 :
    Nat :=
  Nat.add ec24948_5067_1_272 ec24948_5067_1_308

@[reducible] noncomputable def ec24948_5067_1_396 :
    Nat :=
  Nat.add ec24948_5067_1_270 ec24948_5067_1_324

@[reducible] noncomputable def ec24948_5067_1_404 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec24948_5067_1_384

@[reducible] noncomputable def ec24948_5067_1_407 :
    Nat :=
  ec24948_5067_1_13 ec24948_5067_1_386

@[reducible] noncomputable def ec24948_5067_1_410 :
    Nat :=
  Nat.add ec24948_5067_1_325 ec24948_5067_1_298

@[reducible] noncomputable def ec24948_5067_1_411 :
    Nat :=
  Nat.add ec24948_5067_1_291 ec24948_5067_1_319

@[reducible] noncomputable def ec24948_5067_1_415 :
    Nat :=
  Nat.add ec24948_5067_1_327 ec24948_5067_1_288

@[reducible] noncomputable def ec24948_5067_1_418 :
    Nat :=
  Nat.add ec24948_5067_1_330 ec24948_5067_1_296

@[reducible] noncomputable def ec24948_5067_1_420 :
    Nat :=
  Nat.add ec24948_5067_1_289 ec24948_5067_1_335

@[reducible] noncomputable def ec24948_5067_1_421 :
    Nat :=
  ec24948_5067_1_40 ec24948_5067_1_411

@[reducible] noncomputable def ec24948_5067_1_430 :
    Nat :=
  ec24948_5067_1_13 ec24948_5067_1_420

theorem ec24948_5067_1_436 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397 ec24948_5067_1_107 ec24948_5067_1_397 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397

theorem ec24948_5067_1_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397

theorem ec24948_5067_1_446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397

theorem ec24948_5067_1_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397

theorem ec24948_5067_1_449 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_5067_1_438

theorem ec24948_5067_1_450 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_438 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_438 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_5067_1_438

theorem ec24948_5067_1_451 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_438 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_5067_1_438

@[reducible] noncomputable def ec24948_5067_1_462 :
    Nat :=
  Nat.add ec24948_5067_1_410 ec24948_5067_1_229

@[reducible] noncomputable def ec24948_5067_1_472 :
    Nat :=
  ec24948_5067_1_39 ec24948_5067_1_462

@[reducible] noncomputable def ec24948_5067_1_474 :
    Nat :=
  Nat.add ec24948_5067_1_415 ec24948_5067_1_264

@[reducible] noncomputable def ec24948_5067_1_475 :
    Nat :=
  Nat.add ec24948_5067_1_418 ec24948_5067_1_280

@[reducible] noncomputable def ec24948_5067_1_478 :
    Nat :=
  ec24948_5067_1_13 ec24948_5067_1_475

@[reducible] noncomputable def ec24948_5067_1_479 :
    Nat :=
  ec24948_5067_1_40 ec24948_5067_1_474

theorem ec24948_5067_1_483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_167 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458

theorem ec24948_5067_1_485 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460 ec24948_5067_1_152 ec24948_5067_1_460 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460

theorem ec24948_5067_1_487 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_167 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458

theorem ec24948_5067_1_489 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458

theorem ec24948_5067_1_490 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_152 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460

theorem ec24948_5067_1_493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460

theorem ec24948_5067_1_496 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_152 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460

theorem ec24948_5067_1_497 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458 ec24948_5067_1_167 ec24948_5067_1_458 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458

theorem ec24948_5067_1_502 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_501 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_501 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_5067_1_501

theorem ec24948_5067_1_503 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_488 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_488 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_488 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_5067_1_488

theorem ec24948_5067_1_504 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_5067_1_488

theorem ec24948_5067_1_505 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_488 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_488 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_5067_1_488

theorem ec24948_5067_1_506 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_501 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_501 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_5067_1_501

theorem ec24948_5067_1_507 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_501 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_501 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_501 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec24948_5067_1_501

theorem ec24948_5067_1_508 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_488 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_488 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec24948_5067_1_488

theorem ec24948_5067_1_509 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_501 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_501 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_501 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_5067_1_501

theorem ec24948_5067_1_511 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_501 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_501 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_5067_1_501

theorem ec24948_5067_1_512 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_488 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_5067_1_488

theorem ec24948_5067_1_513 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473

theorem ec24948_5067_1_514 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473 ec24948_5067_1_116 ec24948_5067_1_473 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473

theorem ec24948_5067_1_517 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473

theorem ec24948_5067_1_518 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473

theorem ec24948_5067_1_521 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_520 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_5067_1_520

theorem ec24948_5067_1_522 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_520 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_520 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec24948_5067_1_520

theorem ec24948_5067_1_523 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_5067_1_520

theorem ec24948_5067_1_557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 (ec24948_5067_1_535 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 (ec24948_5067_1_535 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_172 (ec24948_5067_1_535 g)

theorem ec24948_5067_1_558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 (ec24948_5067_1_535 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109 (ec24948_5067_1_535 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_109 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_149 (ec24948_5067_1_535 g)

theorem ec24948_5067_1_559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 (ec24948_5067_1_535 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109 (ec24948_5067_1_535 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_109 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_168 (ec24948_5067_1_535 g)

theorem ec24948_5067_1_561 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 ec24948_5067_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109 ec24948_5067_1_536) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_109 d) :=
  ec24948_5067_1_149 ec24948_5067_1_536

theorem ec24948_5067_1_562 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 ec24948_5067_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec24948_5067_1_109 ec24948_5067_1_536) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_109 d) :=
  ec24948_5067_1_168 ec24948_5067_1_536

theorem ec24948_5067_1_565 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 ec24948_5067_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 ec24948_5067_1_536 d t :=
  ec24948_5067_1_172 ec24948_5067_1_536

theorem ec24948_5067_1_566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_563 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_563 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_563 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_5067_1_563 g)

theorem ec24948_5067_1_567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_563 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_563 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5067_1_563 g)

theorem ec24948_5067_1_568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_563 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_563 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5067_1_563 g)

theorem ec24948_5067_1_569 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_555 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_5067_1_555

theorem ec24948_5067_1_570 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec24948_5067_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_5067_1_555

theorem ec24948_5067_1_579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_155 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g)

theorem ec24948_5067_1_580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5067_1_155 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g)

theorem ec24948_5067_1_582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g) ec24948_5067_1_155 (ec24948_5067_1_539 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g)

theorem ec24948_5067_1_583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g)

theorem ec24948_5067_1_584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_581 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_581 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5067_1_581 g)

theorem ec24948_5067_1_585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_581 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_581 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5067_1_581 g)

theorem ec24948_5067_1_586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_581 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_581 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_5067_1_581 g)

theorem ec24948_5067_1_587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5067_1_581 g)

theorem ec24948_5067_1_590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5067_1_581 g)

@[reducible] noncomputable def ec24948_5067_1_595 :
    Nat :=
  Nat.add ec24948_5067_1_395 ec24948_5067_1_479

@[reducible] noncomputable def ec24948_5067_1_596 :
    Nat :=
  Nat.add ec24948_5067_1_396 ec24948_5067_1_478

@[reducible] noncomputable def ec24948_5067_1_600 :
    Nat :=
  Nat.add ec24948_5067_1_421 ec24948_5067_1_472

theorem ec24948_5067_1_629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_581 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5067_1_88) ec24948_5067_1_253 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5067_1_581 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_5067_1_88)) (Nat.mul n ec24948_5067_1_253) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_585 g ec24948_5067_1_88 ec24948_5067_1_253

theorem ec24948_5067_1_635 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397 ec24948_5067_1_77 ec24948_5067_1_336 :=
  ec24948_5067_1_446 ec24948_5067_1_77 ec24948_5067_1_50 ec24948_5067_1_336 ec24948_5067_1_436

theorem ec24948_5067_1_665 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460 ec24948_5067_1_110 ec24948_5067_1_399 :=
  ec24948_5067_1_493 ec24948_5067_1_110 ec24948_5067_1_56 ec24948_5067_1_399 ec24948_5067_1_485

theorem ec24948_5067_1_666 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458 ec24948_5067_1_99 ec24948_5067_1_398 :=
  ec24948_5067_1_489 ec24948_5067_1_99 ec24948_5067_1_56 ec24948_5067_1_398 ec24948_5067_1_497

theorem ec24948_5067_1_670 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473 ec24948_5067_1_80 ec24948_5067_1_424 :=
  ec24948_5067_1_517 ec24948_5067_1_80 ec24948_5067_1_50 ec24948_5067_1_424 ec24948_5067_1_514

theorem ec24948_5067_1_673 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397 ec24948_5067_1_3 ec24948_5067_1_206 :=
  ec24948_5067_1_446 ec24948_5067_1_3 ec24948_5067_1_51 ec24948_5067_1_206 ec24948_5067_1_635

theorem ec24948_5067_1_692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g) ec24948_5067_1_103 (ec24948_5067_1_515 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_583 g ec24948_5067_1_103 (ec24948_5067_1_60 g) (ec24948_5067_1_515 g) (ec24948_5067_1_582 g)

theorem ec24948_5067_1_693 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460 ec24948_5067_1_76 ec24948_5067_1_338 :=
  ec24948_5067_1_493 ec24948_5067_1_76 ec24948_5067_1_51 ec24948_5067_1_338 ec24948_5067_1_665

theorem ec24948_5067_1_694 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458 ec24948_5067_1_73 ec24948_5067_1_343 :=
  ec24948_5067_1_489 ec24948_5067_1_73 ec24948_5067_1_50 ec24948_5067_1_343 ec24948_5067_1_666

theorem ec24948_5067_1_696 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473 ec24948_5067_1_8 ec24948_5067_1_224 :=
  ec24948_5067_1_517 ec24948_5067_1_8 ec24948_5067_1_345 ec24948_5067_1_224 ec24948_5067_1_670

theorem ec24948_5067_1_701 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460 ec24948_5067_1_47 ec24948_5067_1_211 :=
  ec24948_5067_1_493 ec24948_5067_1_47 ec24948_5067_1_58 ec24948_5067_1_211 ec24948_5067_1_693

theorem ec24948_5067_1_702 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458 ec24948_5067_1_17 ec24948_5067_1_191 :=
  ec24948_5067_1_489 ec24948_5067_1_17 ec24948_5067_1_62 ec24948_5067_1_191 ec24948_5067_1_694

theorem ec24948_5067_1_715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g) ec24948_5067_1_64 (ec24948_5067_1_466 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_583 g ec24948_5067_1_64 ec24948_5067_1_62 (ec24948_5067_1_466 g) (ec24948_5067_1_692 g)

theorem ec24948_5067_1_716 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5067_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_152 (nat_lit 1)) :=
  ec24948_5067_1_490 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec24948_5067_1_701

theorem ec24948_5067_1_717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5067_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_167 (nat_lit 1)) :=
  ec24948_5067_1_487 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec24948_5067_1_702

theorem ec24948_5067_1_723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g) ec24948_5067_1_34 (ec24948_5067_1_419 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_583 g ec24948_5067_1_34 ec24948_5067_1_88 (ec24948_5067_1_419 g) (ec24948_5067_1_715 g)

theorem ec24948_5067_1_724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5067_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5067_1_155 ec24948_5067_1_34) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_579 g ec24948_5067_1_34 ec24948_5067_1_88 (ec24948_5067_1_419 g) (ec24948_5067_1_715 g)

theorem ec24948_5067_1_736 :
    @LE.le.{0} Real Real.instLE ec24948_5067_1_127 ec24948_5067_1_89 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec24948_5067_1_116 ec24948_5067_1_473 (Nat.add ec24948_5067_1_352 ec24948_5067_1_387) ec24948_5067_1_127 ec24948_5067_1_89 (Nat.mul (nat_lit 297) ec24948_5067_1_150) (Nat.mul (nat_lit 128) ec24948_5067_1_268) (ec24948_5067_1_521 ec24948_5067_1_88 ec24948_5067_1_150 (nat_lit 297) (ec24948_5067_1_518 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec24948_5067_1_696)) (ec24948_5067_1_523 ec24948_5067_1_50 ec24948_5067_1_268 (nat_lit 128) (ec24948_5067_1_513 ec24948_5067_1_80 ec24948_5067_1_50 ec24948_5067_1_424 ec24948_5067_1_514)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_5067_1_520 ec24948_5067_1_352 ec24948_5067_1_387 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_5067_1_520 ec24948_5067_1_348 Bool.false (nat_lit 593) (ec24948_5067_1_522 ec24948_5067_1_88 ec24948_5067_1_345 ec24948_5067_1_165 ec24948_5067_1_207 (ec24948_5067_1_513 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec24948_5067_1_696) (ec24948_5067_1_518 ec24948_5067_1_8 ec24948_5067_1_345 ec24948_5067_1_224 ec24948_5067_1_670) ec24948_5067_1_531)) (ec24948_5067_1_522 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24948_5067_1_345) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24948_5067_1_50) ec24948_5067_1_278 ec24948_5067_1_290 (ec24948_5067_1_523 ec24948_5067_1_345 ec24948_5067_1_217 (nat_lit 594) (ec24948_5067_1_513 ec24948_5067_1_8 ec24948_5067_1_345 ec24948_5067_1_224 ec24948_5067_1_670)) (ec24948_5067_1_521 ec24948_5067_1_50 ec24948_5067_1_261 (nat_lit 256) (ec24948_5067_1_518 ec24948_5067_1_80 ec24948_5067_1_50 ec24948_5067_1_424 ec24948_5067_1_514)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_GaloisAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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
@[reducible] noncomputable def ec23990_3402_1_345 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @OfNat.ofNat.{0} (ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (nat_lit 1) (@One.toOfNat1.{0} (ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_338.{u} C N ec_h2 ec_h3 M))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_346 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @HSMul.hSMul.{0, 0, 0} (ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_325.{u} C M N) (ec23990_3402_1_325.{u} C M N) (@instHSMul.{0, 0} (ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_325.{u} C M N) (ec23990_3402_1_332.{u} C N ec_h2 ec_h3 M))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_347 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ @CommSemiring.toSemiring.{0} (ec23990_3402_1_325.{u} C M N) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{u} C M N inst (fun (c : C) ↦ @Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{u} C M N (fun (c : C) ↦ @Field.toCommRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{u} C M N ec_h2 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{u} C M N ec_h2 ec_h3 inst_1))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_348 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @HMul.hMul.{0, 0, 0} (ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (@instHMul.{0} (ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_336.{u} C N ec_h2 ec_h3 M))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_349 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (e : ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) ↦ And (∀ (g h : ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_325.{u} C M F), ec23990_3402_1_328.{u} C N M (ec23990_3402_1_346.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_334.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_339.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e h) x)) (ec23990_3402_1_334.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_339.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e (ec23990_3402_1_348.{u} C N ec_h2 ec_h3 M g h)) x)) (And (∀ (g : ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (q : ec23990_3402_1_325.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)), ec23990_3402_1_328.{u} C N M (ec23990_3402_1_334.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_339.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) (@ec23990_3402_1_333.{u} C M F ec_h0 (ec23990_3402_1_25.{u} C F ec_h0 ec_h1) (ec23990_3402_1_327.{u} C M F ec_h0 ec_h1) q)) (@ec23990_3402_1_333.{u} C M N ec_h2 (ec23990_3402_1_15.{u} C N ec_h2 ec_h3) (ec23990_3402_1_327.{u} C M N ec_h2 ec_h3) q)) (∀ (g : ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (z : ec23990_3402_1_325.{u} C M N), (∀ (j : ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), (∀ (x : ec23990_3402_1_325.{u} C M F), ec23990_3402_1_328.{u} C N M (ec23990_3402_1_346.{u} C N ec_h2 ec_h3 M j (ec23990_3402_1_334.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_339.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) (ec23990_3402_1_334.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_339.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) → ec23990_3402_1_328.{u} C N M (ec23990_3402_1_346.{u} C N ec_h2 ec_h3 M j z) z) → ec23990_3402_1_329.{u} C F M fun (y : ec23990_3402_1_325.{u} C M F) ↦ ec23990_3402_1_328.{u} C N M (ec23990_3402_1_334.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_339.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) y) z))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_350 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_333.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_351 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_325.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_352 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_327.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_353 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_328.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_354 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_329.{u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_355 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_340.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_356 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_343.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_357 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_341.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_358 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_342.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_359 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_348.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_360 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_335.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_361 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → Inv.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_337.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_362 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_346.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_363 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_345.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_364 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_347.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_365 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_334.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_366 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_339.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_367 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_349.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_368 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_350.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_369 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_352.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_370 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_351.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_371 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_353.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_372 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_354.{u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_373 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_355.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_374 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_357.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_375 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_356.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_376 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_358.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_377 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_378 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_379 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_380 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_381 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → Inv.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_361.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_382 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_365.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_383 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_364.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_384 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_366.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_385 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_367.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_386 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_368.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_387 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_370.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_388 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_369.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_389 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_372.{u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_390 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_371.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_391 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_374.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_392 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_373.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_393 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_375.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_394 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_376.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_395 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_396 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → Inv.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_381.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_397 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_398 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_399 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_382.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_400 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_383.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_401 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_384.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_402 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_385.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_403 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_387.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_404 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_386.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_405 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_388.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_406 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_389.{u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_407 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_390.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_408 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_393.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_409 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_391.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_410 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_392.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_411 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_394.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_412 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_413 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_400.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_414 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_399.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_415 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_401.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_416 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_402.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_417 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Group.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ @Group.ofLeftAxioms.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_336.{u} C N ec_h2 ec_h3 M) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) (ec23990_3402_1_338.{u} C N ec_h2 ec_h3 M) assoc om im

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_418 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Monoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ @DivInvMonoid.toMonoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (@Group.toDivInvMonoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_417.{u} C N ec_h2 ec_h3 M assoc om im))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_419 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_405.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_420 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_403.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_421 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_404.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_422 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_406.{u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_423 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_407.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_424 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_408.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_425 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_409.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_426 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_411.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_427 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_410.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_428 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_429 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_413.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_430 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_414.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_431 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Monoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ ec23990_3402_1_418.{u} C N ec_h2 ec_h3 M assoc om im

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_432 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_415.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_433 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_416.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_434 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_421.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_435 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_419.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_436 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_420.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_437 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_422.{u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_438 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_423.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_439 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_424.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_440 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_427.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_441 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_426.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_442 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_425.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_443 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_444 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_430.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_445 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_429.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_446 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Monoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ ec23990_3402_1_431.{u} C N ec_h2 ec_h3 M assoc om im

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_447 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_432.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_448 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_433.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_449 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_434.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_450 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_436.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_451 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_435.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_452 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_438.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_453 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_437.{u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_454 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_442.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_455 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_441.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_456 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_439.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_457 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_458 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_444.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_459 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_445.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_460 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Monoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ ec23990_3402_1_446.{u} C N ec_h2 ec_h3 M assoc om im

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_461 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_447.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_462 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_448.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_463 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_450.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_464 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_449.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_465 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_451.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_466 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_452.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_467 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_453.{u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_468 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_454.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_469 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_455.{u} C N ec_h2 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_470 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_471 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_459.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_472 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_458.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_473 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_461.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_474 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Monoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ ec23990_3402_1_460.{u} C N ec_h2 ec_h3 M assoc om im

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_475 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_462.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_476 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_463.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_477 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_464.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_478 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_465.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_479 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_466.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_480 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_467.{u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_481 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_482 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_472.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_483 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_471.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_484 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Monoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ ec23990_3402_1_474.{u} C N ec_h2 ec_h3 M assoc om im

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_485 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_473.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_486 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_475.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_487 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_476.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_488 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_478.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_489 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_477.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_490 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_479.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_491 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_481.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_492 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_482.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_493 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_483.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_494 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Monoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ ec23990_3402_1_484.{u} C N ec_h2 ec_h3 M assoc om im

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_495 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_476.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (e : ec23990_3402_1_476.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) ↦ ec23990_3402_1_485.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_496 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_487.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_497 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_488.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_498 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_489.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_499 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_490.{u} C N M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_500 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_501 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_493.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_502 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Monoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ ec23990_3402_1_494.{u} C N ec_h2 ec_h3 M assoc om im

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_503 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_476.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (e : ec23990_3402_1_476.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) ↦ ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_504 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_496.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_505 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3 → Semiring.{0} (ec23990_3402_1_325.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) ↦ ec23990_3402_1_501.{u} C N ec_h2 ec_h3 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_506 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) → (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) → (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) → Monoid.{0} (ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) ↦ ec23990_3402_1_502.{u} C N ec_h2 ec_h3 M assoc om im

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_509 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_222.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M → ec23990_3402_1_220.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_220.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (ec_h5 : ∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) ↦ ec23990_3402_1_224.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_322.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 ec_h5)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_510 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (x : C) → ec23990_3402_1_4.{u} C N x → ec23990_3402_1_4.{u} C N x → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (x : C) ↦ @Eq.{1} (ec23990_3402_1_4.{u} C N x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_511 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (x : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N x) → AddCommMonoid.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (x : C) ↦ @Semiring.toAddCommMonoid.{0} (ec23990_3402_1_4.{u} C N x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_512 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (x : C) {a : ec23990_3402_1_4.{u} C N x}, @Eq.{1} (ec23990_3402_1_4.{u} C N x) a a :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (x : C) ↦ @rfl.{1} (ec23990_3402_1_4.{u} C N x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_513 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (x : C) → (x_1 : Nat) → OfNat.{0} (ec23990_3402_1_4.{u} C N x) x_1 → ec23990_3402_1_4.{u} C N x :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (x : C) ↦ @OfNat.ofNat.{0} (ec23990_3402_1_4.{u} C N x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_514 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → Semifield.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N x) (ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_515 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → DivisionRing.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N x) (ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_516 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → ∀ (x : C), @CharZero.{0} (ec23990_3402_1_4.{u} C N x) (@AddGroupWithOne.toAddMonoidWithOne.{0} (ec23990_3402_1_4.{u} C N x) (@Ring.toAddGroupWithOne.{0} (ec23990_3402_1_4.{u} C N x) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N x) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N x) (ec_h2 x))))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @NumberField.to_charZero.{0} (ec23990_3402_1_4.{u} C N x) (ec_h2 x) (ec_h3 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_517 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → DivisionSemiring.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @Semifield.toDivisionSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_514.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_518 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → @CharZero.{0} (ec23990_3402_1_4.{u} C N x) (@AddGroupWithOne.toAddMonoidWithOne.{0} (ec23990_3402_1_4.{u} C N x) (@Ring.toAddGroupWithOne.{0} (ec23990_3402_1_4.{u} C N x) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_515.{u} C N ec_h2 x)))) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N x) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_515.{u} C N ec_h2 x))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_515.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_519 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @DivisionSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_517.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_520 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N x) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_514.{u} C N ec_h2 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_521 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N x) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_515.{u} C N ec_h2 x))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ ec23990_3402_1_518.{u} C N ec_h2 x (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_522 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → Distrib.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @instDistribOfSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_520.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_523 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → NonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_520.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_524 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → AddCommMonoid.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ ec23990_3402_1_511.{u} C N x (ec23990_3402_1_519.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_525 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → (inst : @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x)) → Group.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) inst inst) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @AlgEquiv.aut.{0, 0} Rat (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_526 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → Mul.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @Distrib.toMul.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_522.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_527 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → Add.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @Distrib.toAdd.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_522.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_528 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → One.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @AddMonoidWithOne.toOne.{0} (ec23990_3402_1_4.{u} C N x) (@AddGroupWithOne.toAddMonoidWithOne.{0} (ec23990_3402_1_4.{u} C N x) (@Ring.toAddGroupWithOne.{0} (ec23990_3402_1_4.{u} C N x) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_515.{u} C N ec_h2 x))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_529 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → NonUnitalNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_523.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_530 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → Zero.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @MulZeroClass.toZero.{0} (ec23990_3402_1_4.{u} C N x) (@instMulZeroClassOfSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_520.{u} C N ec_h2 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_531 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → MulZeroOneClass.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @NonAssocSemiring.toMulZeroOneClass.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_523.{u} C N ec_h2 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_532 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → MulOne.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @MulOneClass.toMulOne.{0} (ec23990_3402_1_4.{u} C N x) (@MulZeroOneClass.toMulOneClass.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_531.{u} C N ec_h2 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_533 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → ec23990_3402_1_4.{u} C N x :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ ec23990_3402_1_513.{u} C N x (nat_lit 0) (@Zero.toOfNat0.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_530.{u} C N ec_h2 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_534 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → ec23990_3402_1_4.{u} C N x :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ ec23990_3402_1_513.{u} C N x (nat_lit 1) (@One.toOfNat1.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_528.{u} C N ec_h2 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_535 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → Group.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ ec23990_3402_1_525.{u} C N ec_h2 x (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_536 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → ec23990_3402_1_4.{u} C N x → ec23990_3402_1_4.{u} C N x → ec23990_3402_1_4.{u} C N x :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @HAdd.hAdd.{0, 0, 0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) (@instHAdd.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_527.{u} C N ec_h2 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_537 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → Group.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_518.{u} C N ec_h2 x (ec23990_3402_1_516.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_518.{u} C N ec_h2 x (ec23990_3402_1_516.{u} C N ec_h2 ec_h3 x))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ ec23990_3402_1_525.{u} C N ec_h2 x (ec23990_3402_1_518.{u} C N ec_h2 x (ec23990_3402_1_516.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_538 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → ec23990_3402_1_4.{u} C N x → ec23990_3402_1_4.{u} C N x → ec23990_3402_1_4.{u} C N x :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @HMul.hMul.{0, 0, 0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) (@instHMul.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_526.{u} C N ec_h2 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_539 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → @Module.{0, 0} NNRat (ec23990_3402_1_4.{u} C N x) (@CommSemiring.toSemiring.{0} NNRat instCommSemiringNNRat) (@Semiring.toAddCommMonoid.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_519.{u} C N ec_h2 x)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @Algebra.toModule.{0, 0} NNRat (ec23990_3402_1_4.{u} C N x) instCommSemiringNNRat (ec23990_3402_1_519.{u} C N ec_h2 x) (@DivisionSemiring.toNNRatAlgebra.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_517.{u} C N ec_h2 x) (ec23990_3402_1_516.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_540 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → @DistribMulAction.{0, 0} Rat (ec23990_3402_1_4.{u} C N x) (@Semiring.toMonoid.{0} Rat ec23990_3402_1_6) (@AddCommMonoid.toAddMonoid.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_511.{u} C N x (ec23990_3402_1_520.{u} C N ec_h2 x))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @Module.toDistribMulAction.{0, 0} Rat (ec23990_3402_1_4.{u} C N x) ec23990_3402_1_6 (ec23990_3402_1_511.{u} C N x (ec23990_3402_1_520.{u} C N ec_h2 x)) (@Algebra.toModule.{0, 0} Rat (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_541 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → FunLike.{1, 1, 1} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @AlgEquiv.instFunLike.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_542 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @Eq.{1} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_543 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → Group.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) → DivInvMonoid.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @Group.toDivInvMonoid.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_544 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → Monoid.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) → MulOneClass.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @Monoid.toMulOneClass.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_545 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → DivInvMonoid.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) → Monoid.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @DivInvMonoid.toMonoid.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_546 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) → ec23990_3402_1_4.{u} C N x → ec23990_3402_1_4.{u} C N x :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @DFunLike.coe.{1, 1, 1} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_4.{u} C N x) (fun (x_1 : ec23990_3402_1_4.{u} C N x) ↦ ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_541.{u} C N ec_h2 ec_h3 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_547 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → Monoid.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ ec23990_3402_1_545.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_543.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_535.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_548 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → InvOneClass.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @DivInvOneMonoid.toInvOneClass.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@DivisionMonoid.toDivInvOneMonoid.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@Group.toDivisionMonoid.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_537.{u} C N ec_h2 ec_h3 x)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_549 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C), @AlgHomClass.{0, 0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (@EquivLike.toFunLike.{1, 1, 1} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) (@AlgEquiv.instEquivLike.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @AlgEquivClass.toAlgHomClass.{0, 0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (@AlgEquiv.instEquivLike.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@AlgEquiv.instAlgEquivClass.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_550 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @OfNat.ofNat.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (nat_lit 1) (@One.toOfNat1.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@InvOneClass.toOne.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_548.{u} C N ec_h2 ec_h3 x)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_551 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C), @RingHomClass.{0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_520.{u} C N ec_h2 x)) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_520.{u} C N ec_h2 x)) (ec23990_3402_1_541.{u} C N ec_h2 ec_h3 x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @AlgHomClass.toRingHomClass.{0, 0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_541.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_549.{u} C N ec_h2 ec_h3 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_552 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @HMul.hMul.{0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@instHMul.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@MulOne.toMul.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@MulOneClass.toMulOne.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_544.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_545.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_543.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_537.{u} C N ec_h2 ec_h3 x)))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_553 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C), @MonoidWithZeroHomClass.{0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) (@NonAssocSemiring.toMulZeroOneClass.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_523.{u} C N ec_h2 x)) (@NonAssocSemiring.toMulZeroOneClass.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_523.{u} C N ec_h2 x)) (ec23990_3402_1_541.{u} C N ec_h2 ec_h3 x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @RingHomClass.toMonoidWithZeroHomClass.{0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_523.{u} C N ec_h2 x) (ec23990_3402_1_523.{u} C N ec_h2 x) (ec23990_3402_1_541.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_551.{u} C N ec_h2 ec_h3 x)

end Galois

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end


