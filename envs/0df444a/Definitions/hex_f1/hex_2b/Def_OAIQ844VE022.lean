-- Prove2me | Definitions.hex_f1.hex_2b.Def_OAIQ844VE022
-- name    : OAIQ844VE022
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:50:02.081118+00:00
-- url     : https://prove2.me/theorems/f12b20fe-8c67-5bb0-b8e1-516fd76dbe29
-- title:
--   Definitions bundle OAIQ844VE022 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 575 declarations of OpenAI's Lean: 496 definitions, 2 inductive types or structures, 1 instance and 76 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort`, `OAI.NumberTheory.EffectiveVojta.Fam.cost`, `OAI.NumberTheory.EffectiveVojta.Fam.costTag`, `OAI.NumberTheory.EffectiveVojta.Fam.place`, `OAI.NumberTheory.EffectiveVojta.Fam.placeTag`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolFalse`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.disc`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.test`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Mat`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.det`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_0`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_10`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_100`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_101`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_102`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_103`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_104`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_105`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_106`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_107`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_108`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_109`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_11`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_110`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_111`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_112`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_113`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_114`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_115`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_116`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_117`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_118`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_119`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_12`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_120`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_121`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec3963_1608_1_122` and 458 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Algorithm_CutSpecification`, `EffectiveVojta_ManySortedModel_FieldOperations`, `EffectiveVojta_ManySortedModel_SearchCriterion`, `EffectiveVojta_Quotation`, `EffectiveVojta_Transfer_Determinant`, `EffectiveVojta_Transfer_JetTransfer`, `EffectiveVojta_Transfer_StandardNumberField`, `Transcendence_Arith_Adelic_Basic`, `Transcendence_Arith_AlgHeight_Basic`, `Transcendence_Arith_AlgHeight_Logs`, `Transcendence_Arith_AlgHeight_Operations`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Budget`, `Transcendence_Arith_Place_Product`, `Vojta_Geometry_ArithmeticJacobian_Ramification`, `Vojta_Geometry_Boundary_ChartBounds`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE000`, `OAIQ844VE002` and `OAIQ844VE003` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE044`, `OAIQ844VE045`, `OAIQ844VE046`, `OAIQ844VE047`, `OAIQ844VE048`, `OAIQ844VE053`, `OAIQ844VE054`, `OAIQ844VE055`, `OAIQ844VE056`, `OAIQ844VE057`, `OAIQ844VE065` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_76.hex_27.Def_OAIQ844VE000
import Definitions.hex_e5.hex_7b.Def_OAIQ844VE002
import Definitions.hex_7f.hex_3a.Def_OAIQ844VE003

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Quotation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quoting standard data

Represent a standard input in the model by a numeral and one fixed decoding
symbol, uniformly over the possible inputs.
-/

section

open Encodable

namespace OAI.NumberTheory.EffectiveVojta

universe u

section

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
@[reducible] instance : Named Bool := ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000110001047003531004167) (instOfNatNat (nat_lit 1000110001047003531004167))))⟩

variable {C : Type u}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def ManySortedModel.boolTrue (M : ManySortedModel C) : M.ty (.quote Bool) :=
  M.fn _ ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 392888126149290850255345296) (instOfNatNat (nat_lit 392888126149290850255345296))))) (fun _ => true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def ManySortedModel.boolFalse (M : ManySortedModel C) : M.ty (.quote Bool) :=
  M.fn _ ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 546725365303224334299325551) (instOfNatNat (nat_lit 546725365303224334299325551))))) (fun _ => false)

end

namespace ManySortedModel

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_SearchCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A uniform criterion for search on a promise domain

A request supplies a single finite theory. For each promised input, candidate
outputs form a directed family whose members cannot all fail in a saturated
model of the theory.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable {C : Type u} {I O : Type} [Primcodable I] [Primcodable O]
  [Nonempty I] [Nonempty O] [Named I] [Named O]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Ask the many-sorted model whether output `o` is bad for input `i`. -/
def test (M : ManySortedModel C) (Bad : C → I → O → Prop) (i : I) (o : O) : Prop :=
  M.fn (.quote I ⟶ₛ .quote O ⟶ₛ .prop) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 47447483829904575266484193) (instOfNatNat (nat_lit 47447483829904575266484193))))) Bad (M.quote i) (M.quote o)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Algorithm_CutSpecification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interface to proof search -/

section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Sort of number field elements. -/
abbrev fieldSort : Fam World :=
  ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 433111567371758716097440902) (instOfNatNat (nat_lit 433111567371758716097440902)))), World.F, fun _ => inferInstance⟩

end OAI.NumberTheory.EffectiveVojta.Algorithm
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_Product
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open Function

namespace Place

lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (ite_eq_right h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl

lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one

@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos

@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

/-- Local radius of a fractional ideal: the maximum absolute value it attains. -/
def radius : FracIdeal K →*₀ ℝ where
  toFun I := if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero' := ite_eq_left rfl
  map_one' := by rw [ite_eq_right one_ne_zero, count_one, neg_zero, zpow_zero]
  map_mul' I J := by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [ite_eq_right (mul_ne_zero hI hJ), ite_eq_right hI, ite_eq_right hJ, count_mul K v hI hJ,
      neg_add, zpow_add₀ v.step_pos.ne']

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

/-- Round down a log-radius, in steps. -/
def floorLog (r : ℝ) : ℤ := ⌊r / Real.log v.step⌋

@[simp] lemma floorLog_zero : v.floorLog 0 = 0 := by simp [floorLog]

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_Ramification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two finite-place costs

* `penalty` counts at most one step when coordinates aren't all units.
* `ram` counts (ramification index minus one) steps. Summed with
  local weights, it fits under the log root discriminant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter Function Module

variable {K : Type} [Field K] [NumberField K]

section

/-- Ramification charge at tame rates (not including the local weight).
Only uses e−1 steps even with wild ramification. -/
@[expose]
def ram : Place K → ℝ
  | .inf _ => 0
  | .fin v => (v.e - 1 : ℕ) * step v.place

end -- public

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_StandardNumberField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operations on number fields for transfer

Packaging costs as `Finsupp`s lets us calculate with them (`+`, `⊔`, etc.) after
transfer without manually threading finite support (or internality) arguments.

Uses the places and normalizations of `Transcendence.Arith`, including for weighted sums.
Also uses the step and tame ramification charge of `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld

open OAI.NumberTheory.Transcendence.Arith
open Filter
open scoped Classical

abbrev Cost (K : Type) [Field K] [NumberField K] := Place K →₀ ℝ

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def mean (f : Cost K) : ℝ := ∑ᶠ v : Place K, v.weight * f v

end OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FieldOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic in a many-sorted model: raw operations

Fix context-indexed number fields `K`, in the sense that `K c` is a
number field for each standard context `c`. In a model we have copies
of the number field and the places as `M.ty K`, `M.Place K`. We also have
a copy `M.Cost K` of the type of finitely supported functions on places,
internal real-valued.

These sorts have the evident operations; below we define them with the
model's primitives, stating no laws. For the theory see
`OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open Transfer

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)]

namespace Fam

-- Hide the projection on K.tag in discrimination keys (for matching
-- instances/lemmas correct for arbitrary K against specific families),
-- while still using abbrev for the families below so that e.g.
-- K.cost c is reducibly RealWorld.Cost (K c).
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def placeTag (K : Fam C) := Tag.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 471884531153470474146328975) (instOfNatNat (nat_lit 471884531153470474146328975))))) K.tag
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def costTag (K : Fam C) := Tag.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 161775215832583434767261099) (instOfNatNat (nat_lit 161775215832583434767261099))))) K.tag

abbrev place : Fam C where
  tag := placeTag K
  ty c := OAI.NumberTheory.Transcendence.Arith.Place (K c)
  nonempty _ := ⟨.inf (Classical.ofNonempty)⟩

abbrev cost : Fam C where
  tag := costTag K
  ty c := RealWorld.Cost (K c)
  nonempty _ := ⟨0⟩

end Fam

namespace ManySortedModel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Internal degree over the (internal) rationals. -/
def degree : M.N :=
  M.fn .nat (.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505))))) K.tag) fun c => Module.finrank ℚ (K c)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Log of root discriminant. -/
def disc : M.R :=
  M.fn .real (.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 161775216832586434758261055) (instOfNatNat (nat_lit 161775216832586434758261055))))) K.tag)
    fun c => Real.log |NumberField.discr (K c)| / Module.finrank ℚ (K c)

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ ite_eq_right h)]
  exact localMean_const c

/-! Linearity lemmas in lambda style -/

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Logs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/-! ## Local estimates -/

/-! ## Product formula and integrality -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma log_pair (a : K) :
    light (fun v ↦ log (v.abv a)) ∧ mean K (fun v ↦ log (v.abv a)) = 0 := by
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  have h : (fun v : Emb K ↦ log (v.abv a)) =
      (fun v ↦ log ((v.comap i).place.abv y)) := by
    funext v
    rw [place_abv]; rfl
  rw [h]
  have hf := Place.hasFiniteSupport_log y
  exact ⟨light_comp_place i _ hf, (mean_comp_place i _ hf).trans (Place.product_formula y)⟩

lemma light_log (x : K) : light (fun v ↦ log (v.abv x)) :=
  (log_pair x).1

lemma product_formula (x : K) : mean K (fun v ↦ log (v.abv x)) = 0 :=
  (log_pair x).2

end

/-! ## Local contributions -/

/-- Local log-sup (0 for the zero tuple). -/
def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))

/-- Local log-sup with 1 adjoined. -/
def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)

variable {x : ι → K}

lemma abv_le_exp_logs (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logs x) :=
  (le_ciSup (finiteRange_map hx v.abv).bddAbove i).trans (le_exp_log _)

/-- The log-sup is at most `a` as long as the family is nonzero and
`exp a` is an upper bound. -/
lemma logs_le (hne : x ≠ 0) {a : ℝ} (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logs x ≤ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨i⟩
  have hbd : BddAbove (Set.range (fun j ↦ v.abv (x j))) :=
    ⟨_, Set.forall_mem_range.mpr h⟩
  exact (log_le_iff_le_exp ((v.abv.pos hi).trans_le (le_ciSup hbd i))).mpr (ciSup_le h)

@[simp] lemma logs_zero : v.logs (0 : ι → K) = 0 := by
  cases isEmpty_or_nonempty ι <;> simp [logs]

lemma abv_le_exp_logsAff (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logsAff x) :=
  v.abv_le_exp_logs (finiteRange_option hx 1) (some i)

lemma logsAff_nonneg (hx : (Set.range x).Finite) : 0 ≤ v.logsAff x :=
  by simpa [logsAff] using v.abv_le_exp_logs (finiteRange_option hx 1) none

lemma logsAff_le {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logsAff x ≤ a := by
  refine v.logs_le (Function.ne_iff.mpr ⟨none, one_ne_zero⟩) ?_
  rintro (_ | i)
  · exact (map_one _).trans_le (one_le_exp_iff.mpr ha)
  · exact h i

@[simp] lemma logsAff_zero : v.logsAff (0 : ι → K) = 0 :=
  le_antisymm (v.logsAff_le le_rfl (by simp)) (v.logsAff_nonneg Set.finite_range_const)

lemma logs_const [Nonempty ι] (a : K) :
    v.logs (fun _ : ι ↦ a) = log (v.abv a) := by simp [logs]

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

/-- Local sup of a tuple (intended for finite range). -/
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)

@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]

variable {x : ι → K}

lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i

lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr

lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)

lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩

lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))

lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))

lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)

lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]

lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i

lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])

lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm

lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]

lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring

end Place

variable {x : ι → K}

namespace Emb

variable {E : Type*} [Field E]

lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

end Emb

lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

section

variable [CharZero K] {x : ι → K}

lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dite_eq_left (And.intro hx h)]
  rfl

lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dite_eq_right hx]

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma projectiveHeight_map (f : F) (x : ι → K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx, projectiveHeight_junk]
    have hf : Function.Injective f := (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map, finiteRange_map_iff hf]
  let y i := f (x i)
  have hy : 0 < jointDegree y := (jointDegree_map f x).symm ▸ hx.2
  have := jointDegree_pos_iff.mp hx.2
  have := jointDegree_pos_iff.mp hy
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  have h : (jointField x).map g ≤ jointField y := (jointField_map g x).symm.le
  let i := (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1, projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)

lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl

lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)

end

section

variable [NumberField K] {x : ι → K}

lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm

lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)

lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))

end

/-! ## Mean logs -/

variable [CharZero K]

namespace Emb

variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}

lemma light_logs (hx : (Set.range x).Finite) : light (fun v ↦ v.logs x) := by
  have := numberField_jointField hx
  rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
  unfold logs
  exact light_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)

lemma light_logsAff (hx : (Set.range x).Finite) : light (fun v ↦ v.logsAff x) :=
  light_logs (finiteRange_option hx 1)

lemma mean_logs (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logs x) = projectiveHeight x := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  conv_lhs =>
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
    unfold logs
  exact mean_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)

lemma mean_logsAff (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logsAff x) = affineHeight x :=
  mean_logs (finiteRange_option hx 1)

lemma projectiveHeight_le (hx : (Set.range x).Finite) (hne : x ≠ 0)
    {f : Emb K → ℝ} (hf : light f)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    projectiveHeight x ≤ mean K f := by
  rw [← mean_logs hx]
  exact mean_mono (light_logs hx) hf fun v ↦ v.logs_le hne (h v)

lemma affineHeight_le (hx : (Set.range x).Finite)
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ mean K f := by
  rw [← mean_logsAff hx]
  exact mean_mono (light_logsAff hx) hf fun v ↦ v.logsAff_le (hn v) (h v)

lemma nonneg (hx : (Set.range x).Finite) : 0 ≤ projectiveHeight x := by
  rw [← mean_logs hx]
  by_cases h : x = 0
  · subst x
    simp
    exact (map_zero (mean K)).ge
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← product_formula (x i)]
    refine mean_mono (light_log _) (light_logs hx) fun v ↦ ?_
    exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.abv_le_exp_logs hx i)

end Emb

lemma projectiveHeight_nonneg (x : ι → K) : 0 ≤ projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  · have := jointDegree_pos_iff.mp hx.2
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl,
      projectiveHeight_map]
    exact Emb.nonneg (finiteRange_jointRep hx.1)
  · exact (projectiveHeight_junk hx).ge

lemma Emb.affineHeight_le' [Algebra.IsAlgebraic ℚ K] {x : ι → K}
    {f : Emb K → ℝ} (hf : Emb.light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ Emb.mean K f := by
  by_cases hx : (Set.range x).Finite
  · exact Emb.affineHeight_le hx hf hn h
  · rw [affineHeight, projectiveHeight_junk]
    · exact Emb.mean_nonneg hf hn
    · rw [Option.range_elim]
      exact fun h' ↦ hx (h'.1.subset (Set.subset_insert _ _))

/-! ## Local bounds and denominators -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)

@[simp] lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)

@[simp] lemma height_zero : height (0 : K) = 0 := affineHeight_zero

section Reindex

variable {x : ι → K} {y : κ → K}

lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j

lemma projectiveHeight_congr (h : Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y := by
  by_cases hx : (Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]

lemma affineHeight_of_one (h : 1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Set.insert_eq_of_mem h]

lemma projectiveHeight_const (a : K) : projectiveHeight (fun _ : ι ↦ a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _ : ι ↦ a) = 0 from Subsingleton.elim _ _, projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a

@[simp] lemma height_one : height (1 : K) = 0 :=
  (affineHeight_of_one ⟨(), rfl⟩).trans (projectiveHeight_const 1)

end Reindex

section Powers

@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]

end Powers

/-! ## Arithmetic -/

namespace Emb

/-- A light nonnegative local error budget with a bound on its cost.
A convenience for writing height inequalities. -/
structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost

end Budget

lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))

@[simp] lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const

end Arithmetic

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Boundary_ChartBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Setup of bounds for charts

Work in a rational ultraproduct field with distinguished height scale.
A `Menu` is a family of charts of rational coordinates, including a
base chart such that all the other coordinates are rational functions
in it. Heights are moderate; logarithmic Jacobians nonzero.

We will bound Jacobians in three steps: full cost assuming integer
coordinates; full cost in general; truncated cost.

## Also in this file

Height as half the mean absolute log; on integers, also as
the total of negative logs. Realization of prescribed orders at
finite places. The full (non-truncated) cost.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge

/-! ## Arithmetic -/

/-- Local log size. As with other logs and orders here, the convention at zero
is zero; elements used as coordinates or Jacobians will be eventually nonzero. -/
def logv (v : Place ℚ) (x : ℚ) : ℝ := Real.log (v.abv x)


/-! ## Realizing orders -/


/-! ## Costs -/

variable {A I : Type} [Fintype I]

/-- Full cost at a finite place; zero at infinity. -/
def full (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin _ => ∑ i, |logv v (y i)|

/-! ## Scaling and bounds -/

open Asymptotics


/-! ## Logarithmic Jacobians -/

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_Determinant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The determinant in a many-sorted model: row operations

Transfer some laws for the determinant, which will suffice to identify it externally.
A vector is an internal function on internal naturals; the determinant is a function
of the size and an array of such vectors.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u}

abbrev mat : Fam C := .nat ⟶ₛ vec

abbrev Mat (M : ManySortedModel C) := M.ty mat

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def det {M : ManySortedModel C} (d : M.N) (A : Mat M) : M.Q :=
  M.fn (.nat ⟶ₛ mat ⟶ₛ .rat) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 370129009567864742959073394) (instOfNatNat (nat_lit 370129009567864742959073394))))) (fun _ => World.det) d A

class DetLaws (M : ManySortedModel C) : Prop where
  unit (d : M.N) (A : Mat M) :
    (∀ i < d, A i i = 1) →
    (∀ i < d, ∀ j < d, i ≠ j → A i j = 0) →
    det d A = 1
  alt (d : M.N) (A : Mat M) (i k : M.N) :
    i < d → k < d → i ≠ k →
    (∀ j < d, A i j = A k j) →
    det d A = 0
  lin (d : M.N) (X Y Z : Mat M) (i : M.N) (r s : M.Q) :
    i < d →
    (∀ k < d, k ≠ i → ∀ j < d, X k j = Z k j ∧ Y k j = Z k j) →
    (∀ j < d, Z i j = r * X i j + s * Y i j) →
    det d Z = r * det d X + s * det d Y

@[reducible, expose] noncomputable def ec3963_1608_1_0 :
    OfNat.{0} Rat (nat_lit 1) → Rat :=
  @OfNat.ofNat.{0} Rat (nat_lit 1)

theorem ec3963_1608_1_1 :
    ∀ {a₁ a₂ : Rat} (f : Rat → Prop), @Eq.{1} Rat a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Rat Prop

@[reducible, expose] noncomputable def ec3963_1608_1_2.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_3.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_4 :
    SMul.{0, 0} Rat Rat :=
  @instSMulOfMul.{0} Rat Rat.instMul

@[reducible, expose] noncomputable def ec3963_1608_1_5 :
    HAdd.{0, 0, 0} Rat Rat Rat → Rat → Rat → Rat :=
  @HAdd.hAdd.{0, 0, 0} Rat Rat Rat

@[reducible, expose] noncomputable def ec3963_1608_1_6.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_7 :
    HMul.{0, 0, 0} Rat Rat Rat → Rat → Rat → Rat :=
  @HMul.hMul.{0, 0, 0} Rat Rat Rat

@[reducible, expose] noncomputable def ec3963_1608_1_8.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_9 :
    Zero.{0} Rat :=
  @MulZeroClass.toZero.{0} Rat (@instMulZeroClassOfSemiring.{0} Rat Rat.semiring)

@[reducible, expose] noncomputable def ec3963_1608_1_10.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_11.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_12.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_13 :
    Semiring.{0} Rat :=
  @CommSemiring.toSemiring.{0} Rat (@CommRing.toCommSemiring.{0} Rat Rat.commRing)

@[reducible, expose] noncomputable def ec3963_1608_1_14 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 370129009567864742959073394) (instOfNatNat (nat_lit 370129009567864742959073394)))

@[reducible, expose] noncomputable def ec3963_1608_1_15 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))

@[reducible, expose] noncomputable def ec3963_1608_1_16 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))

@[reducible, expose] noncomputable def ec3963_1608_1_17.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_18 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000449) (instOfNatNat (nat_lit 1000114000449)))

@[reducible, expose] noncomputable def ec3963_1608_1_19 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))

@[reducible, expose] noncomputable def ec3963_1608_1_20.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_8.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_21.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_6.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_22 :
    Rat → Rat → Rat :=
  ec3963_1608_1_7 (@instHMul.{0} Rat Rat.instMul)

@[reducible, expose] noncomputable def ec3963_1608_1_23 :
    Distrib.{0} Rat :=
  @instDistribOfSemiring.{0} Rat ec3963_1608_1_13

@[reducible, expose] noncomputable def ec3963_1608_1_24 :
    Rat → Rat → Rat :=
  ec3963_1608_1_5 (@instHAdd.{0} Rat Rat.instAdd)

@[reducible, expose] noncomputable def ec3963_1608_1_25.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_3.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_3.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_3.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_26.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_11.{ec_u} C (ec3963_1608_1_3.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_27 :
    Add.{0} Rat :=
  @Distrib.toAdd.{0} Rat ec3963_1608_1_23

@[reducible, expose] noncomputable def ec3963_1608_1_28 :
    One.{0} Rat :=
  @AddMonoidWithOne.toOne.{0} Rat (@AddGroupWithOne.toAddMonoidWithOne.{0} Rat (@Ring.toAddGroupWithOne.{0} Rat (@CommRing.toRing.{0} Rat Rat.commRing)))

@[reducible, expose] noncomputable def ec3963_1608_1_29 :
    One.{0} Rat :=
  @AddMonoidWithOne.toOne.{0} Rat (@AddGroupWithOne.toAddMonoidWithOne.{0} Rat (@Ring.toAddGroupWithOne.{0} Rat (@DivisionRing.toRing.{0} Rat Rat.instDivisionRing)))

@[reducible, expose] noncomputable def ec3963_1608_1_30 :
    Mul.{0} Rat :=
  @Distrib.toMul.{0} Rat ec3963_1608_1_23

@[reducible, expose] noncomputable def ec3963_1608_1_31.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_8.{ec_u} C (ec3963_1608_1_17.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_32.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_8.{ec_u} C (ec3963_1608_1_20.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_33 :
    Rat :=
  @OfNat.ofNat.{0} Rat (nat_lit 0) (@Zero.toOfNat0.{0} Rat ec3963_1608_1_9)

@[reducible, expose] noncomputable def ec3963_1608_1_34.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_6.{ec_u} C (ec3963_1608_1_21.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_35.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_26.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_26.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_36.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_26.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_26.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_26.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_37.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_12.{ec_u} C (ec3963_1608_1_26.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_38 :
    Rat :=
  ec3963_1608_1_0 (@One.toOfNat1.{0} Rat ec3963_1608_1_29)

@[reducible, expose] noncomputable def ec3963_1608_1_39 :
    Rat :=
  ec3963_1608_1_0 (@One.toOfNat1.{0} Rat ec3963_1608_1_28)

@[reducible, expose] noncomputable def ec3963_1608_1_40 :
    Rat → Rat → Rat :=
  ec3963_1608_1_5 (@instHAdd.{0} Rat ec3963_1608_1_27)

@[reducible, expose] noncomputable def ec3963_1608_1_41.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_37.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_37.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_37.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec3963_1608_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_42.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec3963_1608_1_37.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_43 :
    Rat → Rat → Rat :=
  ec3963_1608_1_7 (@instHMul.{0} Rat ec3963_1608_1_30)

@[reducible, expose] noncomputable def ec3963_1608_1_44.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec3963_1608_1_37.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_37.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_45.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_37.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_37.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec3963_1608_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_46.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_37.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec3963_1608_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_47.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_37.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_37.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_37.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec3963_1608_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_48.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_37.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_37.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_49.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_37.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_37.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_48.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_50.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_37.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_42.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_51.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_37.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_37.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_44.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_52.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_37.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_37.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_48.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_53.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_12.{ec_u} C (ec3963_1608_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_54.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_11.{ec_u} C (ec3963_1608_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_55.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_53.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_53.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_53.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_56.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_54.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_54.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_54.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_57.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_54.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_54.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec3963_1608_1_54.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_58.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_54.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec3963_1608_1_54.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_59.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_26.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_26.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_3.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_60.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_54.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_54.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_61.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_57.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_62.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_54.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_63.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_54.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_64.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_12.{ec_u} C (ec3963_1608_1_53.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_65.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_11.{ec_u} C (ec3963_1608_1_54.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_66.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_53.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_53.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_55.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_67.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_54.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_56.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_68.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec3963_1608_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_69.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec3963_1608_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_70.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec3963_1608_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_71.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_65.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_65.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_72.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_64.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_64.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_64.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_73.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec3963_1608_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_74.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_65.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec3963_1608_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_75.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec3963_1608_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_76.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_75.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_77.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_74.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_78.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_69.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_79.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_11.{ec_u} C (ec3963_1608_1_64.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_80.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_11.{ec_u} C (ec3963_1608_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_81.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_76.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_82.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_64.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_64.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_72.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_83.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_65.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_71.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_84.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_80.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec3963_1608_1_80.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_85.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_79.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_79.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_79.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_86.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_37.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_49.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_35.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_87.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_84.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_88.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_89.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_10.{ec_u} C (ec3963_1608_1_79.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_90.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_79.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_79.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_85.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_91.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_88.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_92.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_79.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_79.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_85.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_93.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_89.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_89.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_89.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_94.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instAdd) a b

@[reducible, expose] noncomputable def ec3963_1608_1_95.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instMul) a b

@[reducible, expose] noncomputable def ec3963_1608_1_96.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_97.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_10.{ec_u} C (ec3963_1608_1_89.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_98.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@AddMonoidWithOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instDivisionRing)))))

@[reducible, expose] noncomputable def ec3963_1608_1_99.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_93.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_100.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_61.{ec_u} C (ec3963_1608_1_50.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_101.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_93.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_102.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_97.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_97.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_103.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_37.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_52.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_59.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_104.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec3963_1608_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_105.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_97.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_97.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec3963_1608_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_106.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_97.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec3963_1608_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_107.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec3963_1608_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_108.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_54.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_67.{ec_u} C (ec3963_1608_1_50.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_109.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_110.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_97.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_111.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_112.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_107.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_113.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_107.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_114.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_115.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_116.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_11.{ec_u} C (ec3963_1608_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_117.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_102.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_118.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_102.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_119.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_102.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_120.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_113.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_121.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_116.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec3963_1608_1_116.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_122.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_116.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec3963_1608_1_116.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_123.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_116.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec3963_1608_1_116.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec3963_1608_1_116.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_124.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec3963_1608_1_116.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_125.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec3963_1608_1_116.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_126.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_116.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_116.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_116.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec3963_1608_1_116.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_127.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_122.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_128.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_122.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_129.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_124.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_130.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_124.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_131.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_122.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_132.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_11.{ec_u} C (ec3963_1608_1_116.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_133.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_21.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (ec3963_1608_1_21.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_113.{ec_u} C (ec3963_1608_1_21.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_134.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_116.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_123.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_135.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_130.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_136.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_77.{ec_u} C (ec3963_1608_1_63.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_137.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_129.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_138.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_116.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_123.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_139.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_130.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_140.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_132.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec3963_1608_1_132.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_141.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec3963_1608_1_34.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (ec3963_1608_1_34.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_104.{ec_u} C (ec3963_1608_1_34.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_142.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_132.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_143.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_140.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_144.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_145.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_140.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_146.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_21.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (ec3963_1608_1_21.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_129.{ec_u} C (ec3963_1608_1_21.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_147.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_144.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_148.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_144.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_149.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec3963_1608_1_34.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (ec3963_1608_1_34.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_125.{ec_u} C (ec3963_1608_1_34.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_150.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_54.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_56.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_86.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_151.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_87.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_152.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_68.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.semiring)))

@[reducible, expose] noncomputable def ec3963_1608_1_153.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_54.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_67.{ec_u} C (ec3963_1608_1_103.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_154.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_77.{ec_u} C (ec3963_1608_1_108.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_155.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_93.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_79.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_156.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_74.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_150.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_157.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_131.{ec_u} C (ec3963_1608_1_109.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_158.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_77.{ec_u} C (ec3963_1608_1_153.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_159.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (ec3963_1608_1_20.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_76.{ec_u} C (ec3963_1608_1_20.{ec_u} C) (ec3963_1608_1_68.{ec_u} C (ec3963_1608_1_32.{ec_u} C) ec3963_1608_1_18 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b)

@[reducible, expose] noncomputable def ec3963_1608_1_160.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_143.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_161.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_101.{ec_u} C (ec3963_1608_1_90.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_64.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)))

@[reducible, expose] noncomputable def ec3963_1608_1_162.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_99.{ec_u} C (ec3963_1608_1_92.{ec_u} C (ec3963_1608_1_82.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec3963_1608_1_53.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C))))

@[reducible, expose] noncomputable def ec3963_1608_1_163.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (ec3963_1608_1_21.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_133.{ec_u} C (ec3963_1608_1_141.{ec_u} C ec3963_1608_1_15 (ec3963_1608_1_95.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_164.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_99.{ec_u} C (ec3963_1608_1_92.{ec_u} C (ec3963_1608_1_82.{ec_u} C (ec3963_1608_1_66.{ec_u} C (@ec3963_1608_1_42.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)))))

@[reducible, expose] noncomputable def ec3963_1608_1_165.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_143.{ec_u} C (ec3963_1608_1_134.{ec_u} C (ec3963_1608_1_109.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_166.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_88.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec3963_1608_1_84.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec3963_1608_1_71.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_150.{ec_u} C)))

@[reducible, expose] noncomputable def ec3963_1608_1_167.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (ec3963_1608_1_21.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_146.{ec_u} C (ec3963_1608_1_149.{ec_u} C ec3963_1608_1_15 (ec3963_1608_1_95.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_168.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_99.{ec_u} C (ec3963_1608_1_92.{ec_u} C (ec3963_1608_1_82.{ec_u} C (ec3963_1608_1_66.{ec_u} C (@ec3963_1608_1_49.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_35.{ec_u} C)))))

@[reducible, expose] noncomputable def ec3963_1608_1_169.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_101.{ec_u} C (ec3963_1608_1_90.{ec_u} C (@ec3963_1608_1_72.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec3963_1608_1_55.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec3963_1608_1_52.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_59.{ec_u} C)))))

@[reducible, expose] noncomputable def ec3963_1608_1_170.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_117.{ec_u} C (ec3963_1608_1_162.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_171.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_117.{ec_u} C (ec3963_1608_1_164.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_172.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_131.{ec_u} C (ec3963_1608_1_119.{ec_u} C (ec3963_1608_1_161.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_173.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_117.{ec_u} C (ec3963_1608_1_168.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_174.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_114.{ec_u} C (ec3963_1608_1_169.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_175.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_119.{ec_u} C (ec3963_1608_1_169.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_176.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_70.{ec_u} C (ec3963_1608_1_70.{ec_u} C (@ec3963_1608_1_69.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_154.{ec_u} C) (ec3963_1608_1_136.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec3963_1608_1_65.{ec_u} C)))

@[reducible, expose] noncomputable def ec3963_1608_1_177.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_54.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_54.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@ec3963_1608_1_62.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec3963_1608_1_62.{ec_u} C (ec3963_1608_1_20.{ec_u} C) (ec3963_1608_1_58.{ec_u} C (ec3963_1608_1_32.{ec_u} C) ec3963_1608_1_18 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec3963_1608_1_100.{ec_u} C)) (ec3963_1608_1_61.{ec_u} C (ec3963_1608_1_103.{ec_u} C))))

@[reducible, expose] noncomputable def ec3963_1608_1_178.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_65.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_70.{ec_u} C (ec3963_1608_1_73.{ec_u} C (ec3963_1608_1_81.{ec_u} C (ec3963_1608_1_159.{ec_u} C (ec3963_1608_1_136.{ec_u} C)) (ec3963_1608_1_158.{ec_u} C)))

@[reducible, expose] noncomputable def ec3963_1608_1_179.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_107.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec3963_1608_1_112.{ec_u} C (ec3963_1608_1_17.{ec_u} C) (ec3963_1608_1_104.{ec_u} C (ec3963_1608_1_31.{ec_u} C) ec3963_1608_1_14 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.det) (ec3963_1608_1_174.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_180.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_116.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_116.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_126.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@ec3963_1608_1_130.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec3963_1608_1_130.{ec_u} C (ec3963_1608_1_20.{ec_u} C) (ec3963_1608_1_125.{ec_u} C (ec3963_1608_1_32.{ec_u} C) ec3963_1608_1_18 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec3963_1608_1_157.{ec_u} C)) (ec3963_1608_1_131.{ec_u} C (ec3963_1608_1_175.{ec_u} C))))

@[reducible, expose] noncomputable def ec3963_1608_1_181.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_147.{ec_u} C (ec3963_1608_1_148.{ec_u} C (ec3963_1608_1_145.{ec_u} C (ec3963_1608_1_138.{ec_u} C (ec3963_1608_1_170.{ec_u} C))) (ec3963_1608_1_165.{ec_u} C)) (ec3963_1608_1_160.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_182.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_3.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_25.{ec_u} C (ec3963_1608_1_36.{ec_u} C (ec3963_1608_1_41.{ec_u} C (ec3963_1608_1_51.{ec_u} C (ec3963_1608_1_177.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec3963_1608_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec3963_1608_1_62.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec3963_1608_1_62.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec3963_1608_1_57.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_86.{ec_u} C)) (ec3963_1608_1_100.{ec_u} C)) (ec3963_1608_1_100.{ec_u} C)) (ec3963_1608_1_58.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) ec3963_1608_1_19 (ec3963_1608_1_98.{ec_u} C))))) (ec3963_1608_1_41.{ec_u} C (ec3963_1608_1_51.{ec_u} C (ec3963_1608_1_177.{ec_u} C (ec3963_1608_1_60.{ec_u} C (ec3963_1608_1_178.{ec_u} C (ec3963_1608_1_176.{ec_u} C (ec3963_1608_1_78.{ec_u} C (@ec3963_1608_1_76.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec3963_1608_1_76.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec3963_1608_1_156.{ec_u} C) (ec3963_1608_1_154.{ec_u} C)) (ec3963_1608_1_136.{ec_u} C)) (ec3963_1608_1_152.{ec_u} C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec3963_1608_1_37.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec3963_1608_1_47.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec3963_1608_1_47.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_17.{ec_u} C) (ec3963_1608_1_46.{ec_u} C (ec3963_1608_1_31.{ec_u} C) ec3963_1608_1_14 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.det) (@ec3963_1608_1_45.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_59.{ec_u} C))) (@ec3963_1608_1_45.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_35.{ec_u} C))) (ec3963_1608_1_46.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) ec3963_1608_1_19 (ec3963_1608_1_98.{ec_u} C))))))

@[reducible, expose] noncomputable def ec3963_1608_1_183.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_3.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_25.{ec_u} C (ec3963_1608_1_36.{ec_u} C (ec3963_1608_1_51.{ec_u} C (ec3963_1608_1_60.{ec_u} C (ec3963_1608_1_70.{ec_u} C (ec3963_1608_1_73.{ec_u} C (ec3963_1608_1_81.{ec_u} C (ec3963_1608_1_159.{ec_u} C (ec3963_1608_1_154.{ec_u} C)) (ec3963_1608_1_158.{ec_u} C))) (ec3963_1608_1_178.{ec_u} C (ec3963_1608_1_176.{ec_u} C (ec3963_1608_1_70.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_65.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@ec3963_1608_1_88.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec3963_1608_1_88.{ec_u} C (ec3963_1608_1_20.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (ec3963_1608_1_32.{ec_u} C) ec3963_1608_1_18 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec3963_1608_1_151.{ec_u} C)) (ec3963_1608_1_87.{ec_u} C (ec3963_1608_1_83.{ec_u} C (ec3963_1608_1_153.{ec_u} C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec3963_1608_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_91.{ec_u} C (ec3963_1608_1_166.{ec_u} C (ec3963_1608_1_87.{ec_u} C (ec3963_1608_1_83.{ec_u} C (ec3963_1608_1_108.{ec_u} C)))) (ec3963_1608_1_151.{ec_u} C)) (ec3963_1608_1_91.{ec_u} C (ec3963_1608_1_166.{ec_u} C (ec3963_1608_1_87.{ec_u} C (ec3963_1608_1_83.{ec_u} C (ec3963_1608_1_63.{ec_u} C)))) (ec3963_1608_1_151.{ec_u} C))))) (ec3963_1608_1_78.{ec_u} C (@ec3963_1608_1_75.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec3963_1608_1_76.{ec_u} C (ec3963_1608_1_17.{ec_u} C) (ec3963_1608_1_68.{ec_u} C (ec3963_1608_1_31.{ec_u} C) ec3963_1608_1_14 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.det) (ec3963_1608_1_158.{ec_u} C)) (ec3963_1608_1_156.{ec_u} C)) (ec3963_1608_1_152.{ec_u} C)))))))))

@[reducible, expose] noncomputable def ec3963_1608_1_184.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_105.{ec_u} C (ec3963_1608_1_110.{ec_u} C (ec3963_1608_1_180.{ec_u} C (ec3963_1608_1_126.{ec_u} C (ec3963_1608_1_126.{ec_u} C (@ec3963_1608_1_121.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_157.{ec_u} C) (ec3963_1608_1_172.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec3963_1608_1_116.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_116.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (@ec3963_1608_1_144.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec3963_1608_1_144.{ec_u} C (ec3963_1608_1_20.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (ec3963_1608_1_32.{ec_u} C) ec3963_1608_1_18 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec3963_1608_1_160.{ec_u} C)) (ec3963_1608_1_143.{ec_u} C (ec3963_1608_1_134.{ec_u} C (ec3963_1608_1_175.{ec_u} C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec3963_1608_1_132.{ec_u} C) (ec3963_1608_1_142.{ec_u} C (ec3963_1608_1_147.{ec_u} C (ec3963_1608_1_148.{ec_u} C (ec3963_1608_1_145.{ec_u} C (ec3963_1608_1_138.{ec_u} C (ec3963_1608_1_173.{ec_u} C))) (ec3963_1608_1_165.{ec_u} C)) (ec3963_1608_1_160.{ec_u} C)) (ec3963_1608_1_181.{ec_u} C)) (ec3963_1608_1_142.{ec_u} C (ec3963_1608_1_147.{ec_u} C (ec3963_1608_1_148.{ec_u} C (ec3963_1608_1_145.{ec_u} C (ec3963_1608_1_138.{ec_u} C (ec3963_1608_1_171.{ec_u} C))) (ec3963_1608_1_165.{ec_u} C)) (ec3963_1608_1_160.{ec_u} C)) (ec3963_1608_1_181.{ec_u} C)))))))) (ec3963_1608_1_105.{ec_u} C (ec3963_1608_1_110.{ec_u} C (ec3963_1608_1_180.{ec_u} C (@ec3963_1608_1_121.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_139.{ec_u} C (ec3963_1608_1_135.{ec_u} C (ec3963_1608_1_127.{ec_u} C (ec3963_1608_1_170.{ec_u} C)) (ec3963_1608_1_172.{ec_u} C)) (ec3963_1608_1_157.{ec_u} C)) (ec3963_1608_1_137.{ec_u} C (ec3963_1608_1_146.{ec_u} C (ec3963_1608_1_149.{ec_u} C ec3963_1608_1_16 (ec3963_1608_1_94.{ec_u} C)) (ec3963_1608_1_137.{ec_u} C (ec3963_1608_1_167.{ec_u} C (ec3963_1608_1_128.{ec_u} C (ec3963_1608_1_118.{ec_u} C (ec3963_1608_1_155.{ec_u} C)))) (ec3963_1608_1_139.{ec_u} C (ec3963_1608_1_135.{ec_u} C (ec3963_1608_1_127.{ec_u} C (ec3963_1608_1_173.{ec_u} C)) (ec3963_1608_1_172.{ec_u} C)) (ec3963_1608_1_157.{ec_u} C)))) (ec3963_1608_1_137.{ec_u} C (ec3963_1608_1_167.{ec_u} C (ec3963_1608_1_128.{ec_u} C (ec3963_1608_1_118.{ec_u} C (ec3963_1608_1_96.{ec_u} C)))) (ec3963_1608_1_139.{ec_u} C (ec3963_1608_1_135.{ec_u} C (ec3963_1608_1_127.{ec_u} C (ec3963_1608_1_171.{ec_u} C)) (ec3963_1608_1_172.{ec_u} C)) (ec3963_1608_1_157.{ec_u} C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_179.{ec_u} C (ec3963_1608_1_111.{ec_u} C (ec3963_1608_1_162.{ec_u} C))) (ec3963_1608_1_120.{ec_u} C (ec3963_1608_1_133.{ec_u} C (ec3963_1608_1_141.{ec_u} C ec3963_1608_1_16 (ec3963_1608_1_94.{ec_u} C)) (ec3963_1608_1_120.{ec_u} C (ec3963_1608_1_163.{ec_u} C (ec3963_1608_1_115.{ec_u} C (ec3963_1608_1_155.{ec_u} C))) (ec3963_1608_1_179.{ec_u} C (ec3963_1608_1_111.{ec_u} C (ec3963_1608_1_168.{ec_u} C))))) (ec3963_1608_1_120.{ec_u} C (ec3963_1608_1_163.{ec_u} C (ec3963_1608_1_115.{ec_u} C (ec3963_1608_1_96.{ec_u} C))) (ec3963_1608_1_179.{ec_u} C (ec3963_1608_1_111.{ec_u} C (ec3963_1608_1_164.{ec_u} C)))))))

@[reducible, expose] noncomputable def ec3963_1608_1_185.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_105.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec3963_1608_1_97.{ec_u} C) (@ec3963_1608_1_112.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec3963_1608_1_112.{ec_u} C (ec3963_1608_1_20.{ec_u} C) (ec3963_1608_1_104.{ec_u} C (ec3963_1608_1_32.{ec_u} C) ec3963_1608_1_18 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec3963_1608_1_114.{ec_u} C (ec3963_1608_1_161.{ec_u} C))) (ec3963_1608_1_174.{ec_u} C))) (ec3963_1608_1_184.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_186.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_89.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_185.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_187.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_79.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_79.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec3963_1608_1_186.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_188.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_64.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_64.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec3963_1608_1_187.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_189.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_53.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec3963_1608_1_53.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_188.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_190.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_37.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_44.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec3963_1608_1_189.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_191.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_26.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_36.{ec_u} C (ec3963_1608_1_190.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_192.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec3963_1608_1_3.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_25.{ec_u} C (ec3963_1608_1_191.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_193.{ec_u} :
    (C : Type ec_u) → (∀ (c : C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{ec_u} C c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec3963_1608_1_192.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_194.{ec_u} :
    (C : Type ec_u) → {Q : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C → Prop} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C) M → Q M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C Q :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C))

@[reducible, expose] noncomputable def ec3963_1608_1_195.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M :=
  fun (C : Type ec_u) ↦ @ec3963_1608_1_194.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M

@[reducible, expose] noncomputable def ec3963_1608_1_196.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M)

@[reducible, expose] noncomputable def ec3963_1608_1_197.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M)) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M))

theorem ec3963_1608_1_198.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C) M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C) M) (ticket_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C) M) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.mk.{ec_u} C M ticket ticket_1 ticket_2

@[reducible, expose] noncomputable def ec3963_1608_1_199.{ec_u} :
    (C : Type ec_u) → (∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M)))

@[reducible, expose] noncomputable def ec3963_1608_1_200 :
    (d : Nat) → (Nat → Nat → Rat) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) (A : Nat → Nat → Rat) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A

@[reducible, expose] noncomputable def ec3963_1608_1_201 :
    (d i : Nat) → @LT.lt.{0} Nat instLTNat i d → Fin d :=
  fun (d i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ @Fin.mk d i hi

@[reducible, expose] noncomputable def ec3963_1608_1_202 :
    (d k : Nat) → @LT.lt.{0} Nat instLTNat k d → Fin d :=
  fun (d k : Nat) (hk : @LT.lt.{0} Nat instLTNat k d) ↦ @Fin.mk d k hk

@[reducible, expose] noncomputable def ec3963_1608_1_203.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_196.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec3963_1608_1_183.{ec_u} C) fun (c : C) (d : Nat) (A : Nat → Nat → Rat) (i k : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) (hk : @LT.lt.{0} Nat instLTNat k d) (h : @Ne.{1} Nat i k) (e : ∀ (j : Nat), @LT.lt.{0} Nat instLTNat j d → @Eq.{1} Rat (A i j) (A k j)) ↦ @Matrix.det_zero_of_row_eq.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Rat Rat.commRing (ec3963_1608_1_200 d A) (ec3963_1608_1_201 d i hi) (ec3963_1608_1_202 d k hk) (fun (he : @Eq.{1} (Fin d) (ec3963_1608_1_201 d i hi) (ec3963_1608_1_202 d k hk)) ↦ h (@congrArg.{1, 1} (Fin d) Nat (ec3963_1608_1_201 d i hi) (ec3963_1608_1_202 d k hk) (@Fin.val d) he)) (@funext.{1, 1} (Fin d) (fun (x : Fin d) ↦ Rat) (ec3963_1608_1_200 d A (ec3963_1608_1_201 d i hi)) (ec3963_1608_1_200 d A (ec3963_1608_1_202 d k hk)) fun (j : Fin d) ↦ e (@Fin.val d j) (@Fin.isLt d j)))

@[reducible, expose] noncomputable def ec3963_1608_1_204 :
    (d : Nat) → (Nat → Nat → Rat) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) (Z : Nat → Nat → Rat) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d Z

@[reducible, expose] noncomputable def ec3963_1608_1_205 :
    (d : Nat) → (Nat → Nat → Rat) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) (Y : Nat → Nat → Rat) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d Y

@[reducible, expose] noncomputable def ec3963_1608_1_206 :
    (d : Nat) → (Nat → Nat → Rat) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) (X : Nat → Nat → Rat) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d X

@[reducible, expose] noncomputable def ec3963_1608_1_207 :
    (d i : Nat) → @LT.lt.{0} Nat instLTNat i d → Fin d :=
  fun (d i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ @Fin.mk d i hi

@[reducible, expose] noncomputable def ec3963_1608_1_208 :
    (d : Nat) → Add.{0} (Fin d → Rat) → HAdd.{0, 0, 0} (Fin d → Rat) (Fin d → Rat) (Fin d → Rat) :=
  fun (d : Nat) ↦ @instHAdd.{0} (Fin d → Rat)

@[reducible, expose] noncomputable def ec3963_1608_1_209 :
    (d : Nat) → SMul.{0, 0} Rat Rat → SMul.{0, 0} Rat (Fin d → Rat) :=
  fun (d : Nat) ↦ @Function.hasSMul.{0, 0, 0} (Fin d) Rat Rat

theorem ec3963_1608_1_210 :
    ∀ (d : Nat) {a₁ a₂ : Fin d → Rat} (f : (Fin d → Rat) → Prop), @Eq.{1} (Fin d → Rat) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (d : Nat) ↦ @congrArg.{1, 1} (Fin d → Rat) Prop

@[reducible, expose] noncomputable def ec3963_1608_1_211 :
    (d : Nat) → SMul.{0, 0} Rat (Fin d → Rat) → HSMul.{0, 0, 0} Rat (Fin d → Rat) (Fin d → Rat) :=
  fun (d : Nat) ↦ @instHSMul.{0, 0} Rat (Fin d → Rat)

@[reducible, expose] noncomputable def ec3963_1608_1_212 :
    (d : Nat) → (Fin d → Add.{0} Rat) → Add.{0} (Fin d → Rat) :=
  fun (d : Nat) ↦ @Pi.instAdd.{0, 0} (Fin d) fun (a : Fin d) ↦ Rat

@[reducible, expose] noncomputable def ec3963_1608_1_213 :
    (d : Nat) → (Nat → Nat → Rat) → (i : Nat) → @LT.lt.{0} Nat instLTNat i d → Fin d → Rat :=
  fun (d : Nat) (Z : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_204 d Z (ec3963_1608_1_207 d i hi)

@[reducible, expose] noncomputable def ec3963_1608_1_214 :
    (d : Nat) → (Nat → Nat → Rat) → (i : Nat) → @LT.lt.{0} Nat instLTNat i d → Fin d → Rat :=
  fun (d : Nat) (Y : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_205 d Y (ec3963_1608_1_207 d i hi)

@[reducible, expose] noncomputable def ec3963_1608_1_215 :
    (d : Nat) → (Nat → Nat → Rat) → (i : Nat) → @LT.lt.{0} Nat instLTNat i d → Fin d → Rat :=
  fun (d : Nat) (X : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_206 d X (ec3963_1608_1_207 d i hi)

@[reducible, expose] noncomputable def ec3963_1608_1_216 :
    (d : Nat) → HSMul.{0, 0, 0} Rat (Fin d → Rat) (Fin d → Rat) → Rat → (Fin d → Rat) → Fin d → Rat :=
  fun (d : Nat) ↦ @HSMul.hSMul.{0, 0, 0} Rat (Fin d → Rat) (Fin d → Rat)

theorem ec3963_1608_1_217 :
    ∀ (d : Nat) {a₁ a₂ : Matrix.{0, 0, 0} (Fin d) (Fin d) Rat} (f : Matrix.{0, 0, 0} (Fin d) (Fin d) Rat → Prop), @Eq.{1} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (d : Nat) ↦ @congrArg.{1, 1} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) Prop

@[reducible, expose] noncomputable def ec3963_1608_1_218 :
    (d : Nat) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat → Rat :=
  fun (d : Nat) ↦ @Matrix.det.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Rat Rat.commRing

@[reducible, expose] noncomputable def ec3963_1608_1_219 :
    (d : Nat) → HAdd.{0, 0, 0} (Fin d → Rat) (Fin d → Rat) (Fin d → Rat) → (Fin d → Rat) → (Fin d → Rat) → Fin d → Rat :=
  fun (d : Nat) ↦ @HAdd.hAdd.{0, 0, 0} (Fin d → Rat) (Fin d → Rat) (Fin d → Rat)

@[reducible, expose] noncomputable def ec3963_1608_1_220 :
    Nat → (Nat → Nat → Rat) → Rat :=
  fun (d : Nat) (Y : Nat → Nat → Rat) ↦ ec3963_1608_1_218 d (ec3963_1608_1_205 d Y)

@[reducible, expose] noncomputable def ec3963_1608_1_221 :
    Nat → (Nat → Nat → Rat) → Rat :=
  fun (d : Nat) (X : Nat → Nat → Rat) ↦ ec3963_1608_1_218 d (ec3963_1608_1_206 d X)

@[reducible, expose] noncomputable def ec3963_1608_1_222 :
    Nat → (Nat → Nat → Rat) → Rat → Rat → Rat :=
  fun (d : Nat) (X : Nat → Nat → Rat) (r : Rat) ↦ ec3963_1608_1_40 (ec3963_1608_1_43 r (ec3963_1608_1_221 d X))

@[reducible, expose] noncomputable def ec3963_1608_1_223 :
    (d : Nat) → (Nat → Nat → Rat) → (i : Nat) → @LT.lt.{0} Nat instLTNat i d → (Fin d → Rat) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) (Z : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ @Matrix.updateRow.{0, 0, 0} (Fin d) (Fin d) Rat (instDecidableEqFin d) (ec3963_1608_1_204 d Z) (ec3963_1608_1_207 d i hi)

theorem ec3963_1608_1_224 :
    ∀ (d : Nat) (Z : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) (s : Rat) (u : Fin d → Rat), @Eq.{1} Rat (@Matrix.det.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Rat Rat.commRing (@Matrix.updateRow.{0, 0, 0} (Fin d) (Fin d) Rat (instDecidableEqFin d) (ec3963_1608_1_204 d Z) (ec3963_1608_1_207 d i hi) (@HSMul.hSMul.{0, 0, 0} Rat (Fin d → Rat) (Fin d → Rat) (@instHSMul.{0, 0} Rat (Fin d → Rat) (@Function.hasSMul.{0, 0, 0} (Fin d) Rat Rat (@instSMulOfMul.{0} Rat (@Distrib.toMul.{0} Rat (@instDistribOfSemiring.{0} Rat (@CommSemiring.toSemiring.{0} Rat (@CommRing.toCommSemiring.{0} Rat Rat.commRing))))))) s u))) (@HMul.hMul.{0, 0, 0} Rat Rat Rat (@instHMul.{0} Rat (@Distrib.toMul.{0} Rat (@instDistribOfSemiring.{0} Rat (@CommSemiring.toSemiring.{0} Rat (@CommRing.toCommSemiring.{0} Rat Rat.commRing))))) s (@Matrix.det.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Rat Rat.commRing (@Matrix.updateRow.{0, 0, 0} (Fin d) (Fin d) Rat (instDecidableEqFin d) (ec3963_1608_1_204 d Z) (ec3963_1608_1_207 d i hi) u))) :=
  fun (d : Nat) (Z : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ @Matrix.det_updateRow_smul.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Rat Rat.commRing (ec3963_1608_1_204 d Z) (ec3963_1608_1_207 d i hi)

@[reducible, expose] noncomputable def ec3963_1608_1_225 :
    (d : Nat) → Rat → (Fin d → Rat) → Fin d → Rat :=
  fun (d : Nat) ↦ ec3963_1608_1_216 d (ec3963_1608_1_211 d (ec3963_1608_1_209 d ec3963_1608_1_4))

@[reducible, expose] noncomputable def ec3963_1608_1_226 :
    (d : Nat) → Rat → (Fin d → Rat) → Fin d → Rat :=
  fun (d : Nat) ↦ ec3963_1608_1_216 d (ec3963_1608_1_211 d (ec3963_1608_1_209 d (@instSMulOfMul.{0} Rat ec3963_1608_1_30)))

@[reducible, expose] noncomputable def ec3963_1608_1_227 :
    (d : Nat) → (Nat → Nat → Rat) → (i : Nat) → @LT.lt.{0} Nat instLTNat i d → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) (Z : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_223 d Z i hi (ec3963_1608_1_213 d Z i hi)

@[reducible, expose] noncomputable def ec3963_1608_1_228 :
    (d : Nat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → (i : Nat) → @LT.lt.{0} Nat instLTNat i d → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) (Y Z : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_223 d Z i hi (ec3963_1608_1_214 d Y i hi)

@[reducible, expose] noncomputable def ec3963_1608_1_229 :
    (d : Nat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → (i : Nat) → @LT.lt.{0} Nat instLTNat i d → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) (X Z : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_223 d Z i hi (ec3963_1608_1_215 d X i hi)

@[reducible, expose] noncomputable def ec3963_1608_1_230 :
    (d : Nat) → (Nat → Nat → Rat) → (i : Nat) → Rat → @LT.lt.{0} Nat instLTNat i d → Fin d → Rat :=
  fun (d : Nat) (Y : Nat → Nat → Rat) (i : Nat) (s : Rat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_225 d s (ec3963_1608_1_214 d Y i hi)

@[reducible, expose] noncomputable def ec3963_1608_1_231 :
    (d : Nat) → (Nat → Nat → Rat) → (i : Nat) → Rat → @LT.lt.{0} Nat instLTNat i d → Fin d → Rat :=
  fun (d : Nat) (X : Nat → Nat → Rat) (i : Nat) (r : Rat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_225 d r (ec3963_1608_1_215 d X i hi)

@[reducible, expose] noncomputable def ec3963_1608_1_232 :
    Nat → (Nat → Nat → Rat) → (Nat → Nat → Rat) → Rat → Rat → Rat :=
  fun (d : Nat) (X Y : Nat → Nat → Rat) (r s : Rat) ↦ ec3963_1608_1_222 d X r (ec3963_1608_1_43 s (ec3963_1608_1_220 d Y))

@[reducible, expose] noncomputable def ec3963_1608_1_233 :
    Nat → (Nat → Nat → Rat) → (Nat → Nat → Rat) → Rat → Rat → Rat :=
  fun (d : Nat) (X Y : Nat → Nat → Rat) (r s : Rat) ↦ ec3963_1608_1_24 (ec3963_1608_1_22 r (ec3963_1608_1_221 d X)) (ec3963_1608_1_22 s (ec3963_1608_1_220 d Y))

@[reducible, expose] noncomputable def ec3963_1608_1_234 :
    (d : Nat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → (i : Nat) → Rat → @LT.lt.{0} Nat instLTNat i d → Rat :=
  fun (d : Nat) (Y Z : Nat → Nat → Rat) (i : Nat) (s : Rat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_43 s (ec3963_1608_1_218 d (ec3963_1608_1_228 d Y Z i hi))

@[reducible, expose] noncomputable def ec3963_1608_1_235 :
    (d : Nat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → (i : Nat) → Rat → @LT.lt.{0} Nat instLTNat i d → Rat :=
  fun (d : Nat) (X Z : Nat → Nat → Rat) (i : Nat) (r : Rat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_43 r (ec3963_1608_1_218 d (ec3963_1608_1_229 d X Z i hi))

@[reducible, expose] noncomputable def ec3963_1608_1_236 :
    (d : Nat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → (i : Nat) → Rat → @LT.lt.{0} Nat instLTNat i d → Rat → Rat :=
  fun (d : Nat) (X Z : Nat → Nat → Rat) (i : Nat) (r : Rat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_40 (ec3963_1608_1_235 d X Z i r hi)

@[reducible, expose] noncomputable def ec3963_1608_1_237 :
    (d : Nat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → (i : Nat) → Rat → @LT.lt.{0} Nat instLTNat i d → Rat :=
  fun (d : Nat) (Y Z : Nat → Nat → Rat) (i : Nat) (s : Rat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi (ec3963_1608_1_230 d Y i s hi))

@[reducible, expose] noncomputable def ec3963_1608_1_238 :
    (d : Nat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → (i : Nat) → Rat → Rat → @LT.lt.{0} Nat instLTNat i d → Fin d → Rat :=
  fun (d : Nat) (X Y : Nat → Nat → Rat) (i : Nat) (r s : Rat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_219 d (ec3963_1608_1_208 d (ec3963_1608_1_212 d fun (i : Fin d) ↦ Rat.instAdd)) (ec3963_1608_1_231 d X i r hi) (ec3963_1608_1_230 d Y i s hi)

@[reducible, expose] noncomputable def ec3963_1608_1_239 :
    (d : Nat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → (i : Nat) → Rat → Rat → @LT.lt.{0} Nat instLTNat i d → Rat :=
  fun (d : Nat) (X Y Z : Nat → Nat → Rat) (i : Nat) (r s : Rat) (hi : @LT.lt.{0} Nat instLTNat i d) ↦ ec3963_1608_1_40 (ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi (ec3963_1608_1_231 d X i r hi))) (ec3963_1608_1_237 d Y Z i s hi)

theorem ec3963_1608_1_240 :
    ∀ (d : Nat) (Z : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) (A : Nat → Nat → Rat), (∀ (k : Nat), @LT.lt.{0} Nat instLTNat k d → @Ne.{1} Nat k i → ∀ (j : Nat), @LT.lt.{0} Nat instLTNat j d → @Eq.{1} Rat (A k j) (Z k j)) → @Eq.{1} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi))) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A) :=
  fun (d : Nat) (Z : Nat → Nat → Rat) (i : Nat) (hi : @LT.lt.{0} Nat instLTNat i d) (A : Nat → Nat → Rat) (h : ∀ (k : Nat), @LT.lt.{0} Nat instLTNat k d → @Ne.{1} Nat k i → ∀ (j : Nat), @LT.lt.{0} Nat instLTNat j d → @Eq.{1} Rat (A k j) (Z k j)) ↦ @Matrix.ext.{0, 0, 0} (Fin d) (Fin d) Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi))) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A) fun (k j : Fin d) ↦ @dite.{0} (@Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) k j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A k j)) (@Eq.{1} (Fin d) k (ec3963_1608_1_207 d i hi)) (instDecidableEqFin d k (ec3963_1608_1_207 d i hi)) (fun (he : @Eq.{1} (Fin d) k (ec3963_1608_1_207 d i hi)) ↦ @Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) k j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A k j)) (@Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) (ec3963_1608_1_207 d i hi) j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) k j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A k j)) (@Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) (ec3963_1608_1_207 d i hi) j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j))) (@congrArg.{1, 1} (Fin d) Prop k (ec3963_1608_1_207 d i hi) (fun (_a : Fin d) ↦ @Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) _a j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A _a j)) he)) (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) (ec3963_1608_1_207 d i hi) j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j)) (@Eq.{1} Rat (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) (ec3963_1608_1_207 d i hi) j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j)) (@Eq.{1} Rat (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j))) (@ec3963_1608_1_210 d (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) (ec3963_1608_1_207 d i hi)) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) (fun (_a : Fin d → Rat) ↦ @Eq.{1} Rat (_a j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j)) (@Matrix.updateRow_self.{0, 0, 0} (Fin d) (Fin d) Rat (ec3963_1608_1_204 d Z) (ec3963_1608_1_207 d i hi) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) (instDecidableEqFin d)))) (@Eq.refl.{1} Rat (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi) j)))) fun (he : Not (@Eq.{1} (Fin d) k (ec3963_1608_1_207 d i hi))) ↦ @Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) k j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A k j)) (@Eq.{1} Rat (ec3963_1608_1_204 d Z k j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A k j)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) k j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A k j)) (@Eq.{1} Rat (ec3963_1608_1_204 d Z k j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A k j))) (@ec3963_1608_1_210 d (ec3963_1608_1_223 d Z i hi (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) k) (ec3963_1608_1_204 d Z k) (fun (_a : Fin d → Rat) ↦ @Eq.{1} Rat (_a j) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A k j)) (@Matrix.updateRow_ne.{0, 0, 0} (Fin d) (Fin d) Rat (ec3963_1608_1_204 d Z) (ec3963_1608_1_207 d i hi) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A (ec3963_1608_1_207 d i hi)) (instDecidableEqFin d) k he))) (@Eq.symm.{1} Rat (A (@Fin.val d k) (@Fin.val d j)) (Z (@Fin.val d k) (@Fin.val d j)) (h (@Fin.val d k) (@Fin.isLt d k) (fun (g : @Eq.{1} Nat (@Fin.val d k) i) ↦ he (@Fin.ext d k (ec3963_1608_1_207 d i hi) g)) (@Fin.val d j) (@Fin.isLt d j)))

@[reducible, expose] noncomputable def ec3963_1608_1_241 :
    (Nat → Nat → Rat) → Nat → Nat → Rat :=
  fun (Z : Nat → Nat → Rat) (k j : Nat) ↦ Z k j

@[reducible, expose] noncomputable def ec3963_1608_1_242 :
    (Nat → Nat → Rat) → Nat → Nat → Rat :=
  fun (Z : Nat → Nat → Rat) (k j : Nat) ↦ Z k j

@[reducible, expose] noncomputable def ec3963_1608_1_243.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_193.{ec_u} C fun (c : C) (d : Nat) (X Y Z : Nat → Nat → Rat) (i : Nat) (r s : Rat) (hi : @LT.lt.{0} Nat instLTNat i d) (hsame : ∀ (k : Nat), @LT.lt.{0} Nat instLTNat k d → @Ne.{1} Nat k i → ∀ (j : Nat), @LT.lt.{0} Nat instLTNat j d → And (@Eq.{1} Rat (X k j) (Z k j)) (@Eq.{1} Rat (Y k j) (Z k j))) (hlin : ∀ (j : Nat), @LT.lt.{0} Nat instLTNat j d → @Eq.{1} Rat (Z i j) (ec3963_1608_1_24 (ec3963_1608_1_22 r (X i j)) (ec3963_1608_1_22 s (Y i j)))) ↦ (by (try delta OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.det); exact (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_204 d Z)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_227 d Z i hi)) (ec3963_1608_1_233 d X Y r s)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_204 d Z)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_227 d Z i hi)) (ec3963_1608_1_233 d X Y r s))) (@ec3963_1608_1_217 d (ec3963_1608_1_204 d Z) (ec3963_1608_1_227 d Z i hi) (fun (_a : Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) ↦ @Eq.{1} Rat (ec3963_1608_1_218 d _a) (ec3963_1608_1_233 d X Y r s)) (@Eq.symm.{1} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) (ec3963_1608_1_227 d Z i hi) (ec3963_1608_1_204 d Z) (ec3963_1608_1_240 d Z i hi Z fun (k : Nat) (a : @LT.lt.{0} Nat instLTNat k d) (a_1 : @Ne.{1} Nat k i) (j : Nat) (a_2 : @LT.lt.{0} Nat instLTNat j d) ↦ @Eq.refl.{1} Rat (Z k j))))) (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_227 d Z i hi)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi (ec3963_1608_1_238 d X Y i r s hi))) (ec3963_1608_1_233 d X Y r s)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_227 d Z i hi)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi (ec3963_1608_1_238 d X Y i r s hi))) (ec3963_1608_1_233 d X Y r s))) (@ec3963_1608_1_210 d (ec3963_1608_1_213 d Z i hi) (ec3963_1608_1_238 d X Y i r s hi) (fun (_a : Fin d → Rat) ↦ @Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi _a)) (ec3963_1608_1_233 d X Y r s)) (@funext.{1, 1} (Fin d) (fun (x : Fin d) ↦ Rat) (ec3963_1608_1_213 d Z i hi) (ec3963_1608_1_238 d X Y i r s hi) fun (j : Fin d) ↦ hlin (@Fin.val d j) (@Fin.isLt d j)))) (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi (ec3963_1608_1_238 d X Y i r s hi))) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_239 d X Y Z i r s hi) (ec3963_1608_1_233 d X Y r s)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi (ec3963_1608_1_238 d X Y i r s hi))) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_239 d X Y Z i r s hi) (ec3963_1608_1_233 d X Y r s))) (@ec3963_1608_1_1 (ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi (ec3963_1608_1_219 d (ec3963_1608_1_208 d (ec3963_1608_1_212 d fun (i : Fin d) ↦ ec3963_1608_1_27)) (ec3963_1608_1_231 d X i r hi) (ec3963_1608_1_230 d Y i s hi)))) (ec3963_1608_1_239 d X Y Z i r s hi) (fun (_a : Rat) ↦ @Eq.{1} Rat _a (ec3963_1608_1_233 d X Y r s)) (@Matrix.det_updateRow_add.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Rat Rat.commRing (ec3963_1608_1_204 d Z) (ec3963_1608_1_207 d i hi) (ec3963_1608_1_231 d X i r hi) (ec3963_1608_1_230 d Y i s hi)))) (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_239 d X Y Z i r s hi) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_236 d X Z i r hi (ec3963_1608_1_237 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_239 d X Y Z i r s hi) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_236 d X Z i r hi (ec3963_1608_1_237 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s))) (@ec3963_1608_1_1 (ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi (ec3963_1608_1_226 d r (ec3963_1608_1_215 d X i hi)))) (ec3963_1608_1_235 d X Z i r hi) (fun (_a : Rat) ↦ @Eq.{1} Rat (ec3963_1608_1_40 _a (ec3963_1608_1_237 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (ec3963_1608_1_224 d Z i hi r (ec3963_1608_1_215 d X i hi)))) (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_236 d X Z i r hi (ec3963_1608_1_237 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_236 d X Z i r hi (ec3963_1608_1_234 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_236 d X Z i r hi (ec3963_1608_1_237 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_236 d X Z i r hi (ec3963_1608_1_234 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s))) (@ec3963_1608_1_1 (ec3963_1608_1_218 d (ec3963_1608_1_223 d Z i hi (ec3963_1608_1_226 d s (ec3963_1608_1_214 d Y i hi)))) (ec3963_1608_1_234 d Y Z i s hi) (fun (_a : Rat) ↦ @Eq.{1} Rat (ec3963_1608_1_236 d X Z i r hi _a) (ec3963_1608_1_233 d X Y r s)) (ec3963_1608_1_224 d Z i hi s (ec3963_1608_1_214 d Y i hi)))) (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_236 d X Z i r hi (ec3963_1608_1_234 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_222 d X r (ec3963_1608_1_234 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_236 d X Z i r hi (ec3963_1608_1_234 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_222 d X r (ec3963_1608_1_234 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s))) (@ec3963_1608_1_217 d (ec3963_1608_1_229 d X Z i hi) (ec3963_1608_1_206 d X) (fun (_a : Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) ↦ @Eq.{1} Rat (ec3963_1608_1_40 (ec3963_1608_1_43 r (ec3963_1608_1_218 d _a)) (ec3963_1608_1_234 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (ec3963_1608_1_240 d Z i hi X fun (k : Nat) (h : @LT.lt.{0} Nat instLTNat k d) (h' : @Ne.{1} Nat k i) (j : Nat) (h'' : @LT.lt.{0} Nat instLTNat j d) ↦ @And.left (@Eq.{1} Rat (X k j) (ec3963_1608_1_241 Z k j)) (@Eq.{1} Rat (Y k j) (ec3963_1608_1_241 Z k j)) (hsame k h h' j h'')))) (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_222 d X r (ec3963_1608_1_234 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_232 d X Y r s) (ec3963_1608_1_233 d X Y r s)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_222 d X r (ec3963_1608_1_234 d Y Z i s hi)) (ec3963_1608_1_233 d X Y r s)) (@Eq.{1} Rat (ec3963_1608_1_232 d X Y r s) (ec3963_1608_1_233 d X Y r s))) (@ec3963_1608_1_217 d (ec3963_1608_1_228 d Y Z i hi) (ec3963_1608_1_205 d Y) (fun (_a : Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) ↦ @Eq.{1} Rat (ec3963_1608_1_222 d X r (ec3963_1608_1_43 s (ec3963_1608_1_218 d _a))) (ec3963_1608_1_233 d X Y r s)) (ec3963_1608_1_240 d Z i hi Y fun (k : Nat) (h : @LT.lt.{0} Nat instLTNat k d) (h' : @Ne.{1} Nat k i) (j : Nat) (h'' : @LT.lt.{0} Nat instLTNat j d) ↦ @And.right (@Eq.{1} Rat (X k j) (ec3963_1608_1_242 Z k j)) (@Eq.{1} Rat (Y k j) (ec3963_1608_1_242 Z k j)) (hsame k h h' j h'')))) (@Eq.refl.{1} Rat (ec3963_1608_1_232 d X Y r s))))))))))

@[reducible, expose] noncomputable def ec3963_1608_1_244 :
    Nat → (Nat → Nat → Rat) → Rat :=
  fun (d : Nat) (A : Nat → Nat → Rat) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.det d A

@[reducible, expose] noncomputable def ec3963_1608_1_245 :
    (d : Nat) → (Nat → Nat → Rat) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) (A : Nat → Nat → Rat) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.block d A

@[reducible, expose] noncomputable def ec3963_1608_1_246 :
    (d : Nat) → Zero.{0} Rat → One.{0} Rat → One.{0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) :=
  fun (d : Nat) ↦ @Matrix.one.{0, 0} (Fin d) Rat (instDecidableEqFin d)

@[reducible, expose] noncomputable def ec3963_1608_1_247 :
    (d : Nat) → One.{0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) → OfNat.{0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) (nat_lit 1) :=
  fun (d : Nat) ↦ @One.toOfNat1.{0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat)

@[reducible, expose] noncomputable def ec3963_1608_1_248 :
    (d : Nat) → OfNat.{0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) (nat_lit 1) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) ↦ @OfNat.ofNat.{0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) (nat_lit 1)

@[reducible, expose] noncomputable def ec3963_1608_1_249 :
    (d : Nat) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat → Rat :=
  fun (d : Nat) ↦ @Matrix.det.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Rat Rat.commRing

@[reducible, expose] noncomputable def ec3963_1608_1_250 :
    Nat → (Nat → Nat → Rat) → Rat :=
  fun (d : Nat) (A : Nat → Nat → Rat) ↦ ec3963_1608_1_249 d (ec3963_1608_1_245 d A)

@[reducible, expose] noncomputable def ec3963_1608_1_251 :
    (d : Nat) → Matrix.{0, 0, 0} (Fin d) (Fin d) Rat :=
  fun (d : Nat) ↦ ec3963_1608_1_248 d (ec3963_1608_1_247 d (ec3963_1608_1_246 d ec3963_1608_1_9 ec3963_1608_1_29))

theorem ec3963_1608_1_252 :
    ∀ (d : Nat) (i : Fin d), @LT.lt.{0} Nat instLTNat (@Fin.val d i) d :=
  fun (d : Nat) (i : Fin d) ↦ @Fin.isLt d i

@[reducible, expose] noncomputable def ec3963_1608_1_253 :
    (d : Nat) → Fin d → Nat :=
  fun (d : Nat) (j : Fin d) ↦ @Fin.val d j

@[reducible, expose] noncomputable def ec3963_1608_1_254 :
    (d : Nat) → Fin d → Nat :=
  fun (d : Nat) (i : Fin d) ↦ @Fin.val d i

@[reducible, expose] noncomputable def ec3963_1608_1_255 :
    (d : Nat) → (i j : Fin d) → Decidable (@Eq.{1} (Fin d) i j) :=
  fun (d : Nat) (i j : Fin d) ↦ instDecidableEqFin d i j

@[reducible, expose] noncomputable def ec3963_1608_1_256 :
    (d : Nat) → Fin d → Fin d → Rat :=
  fun (d : Nat) (i j : Fin d) ↦ ec3963_1608_1_251 d i j

@[reducible, expose] noncomputable def ec3963_1608_1_257 :
    (d : Nat) → (Nat → Nat → Rat) → Fin d → Fin d → Rat :=
  fun (d : Nat) (A : Nat → Nat → Rat) (i : Fin d) ↦ ec3963_1608_1_245 d A i

@[reducible, expose] noncomputable def ec3963_1608_1_258 :
    (d : Nat) → Fin d → Fin d → Rat :=
  fun (d : Nat) (i j : Fin d) ↦ @ite.{1} Rat (@Eq.{1} (Fin d) i j) (ec3963_1608_1_255 d i j) ec3963_1608_1_38 ec3963_1608_1_33

theorem ec3963_1608_1_259 :
    ∀ (d : Nat) (i j : Fin d) {a₂ : Rat} (f : Rat → Prop), @Eq.{1} Rat (ec3963_1608_1_258 d i j) a₂ → @Eq.{1} Prop (f (ec3963_1608_1_258 d i j)) (f a₂) :=
  fun (d : Nat) (i j : Fin d) ↦ @ec3963_1608_1_1 (ec3963_1608_1_258 d i j)

theorem ec3963_1608_1_260 :
    ∀ (d : Nat) (A : Nat → Nat → Rat) (i j : Fin d) {β : Prop}, @Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_257 d A i j) (ec3963_1608_1_258 d i j)) β → β → @Eq.{1} Rat (ec3963_1608_1_257 d A i j) (ec3963_1608_1_258 d i j) :=
  fun (d : Nat) (A : Nat → Nat → Rat) (i j : Fin d) ↦ @Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_257 d A i j) (ec3963_1608_1_258 d i j))

@[reducible, expose] noncomputable def ec3963_1608_1_261 :
    (d : Nat) → Fin d → Nat :=
  fun (d : Nat) (i : Fin d) ↦ ec3963_1608_1_254 d i

@[reducible, expose] noncomputable def ec3963_1608_1_262 :
    (d : Nat) → Fin d → Nat :=
  fun (d : Nat) (j : Fin d) ↦ ec3963_1608_1_253 d j

@[reducible, expose] noncomputable def ec3963_1608_1_263 :
    (d : Nat) → (Nat → Nat → Rat) → Fin d → Fin d → Rat :=
  fun (d : Nat) (A : Nat → Nat → Rat) (i : Fin d) ↦ ec3963_1608_1_257 d A i

@[reducible, expose] noncomputable def ec3963_1608_1_264.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M)) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_197.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec3963_1608_1_182.{ec_u} C) fun (c : C) (d : Nat) (A : Nat → Nat → Rat) (h₁ : ∀ (i : Nat), @LT.lt.{0} Nat instLTNat i d → @Eq.{1} Rat (A i i) ec3963_1608_1_38) (h₀ : ∀ (i : Nat), @LT.lt.{0} Nat instLTNat i d → ∀ (j : Nat), @LT.lt.{0} Nat instLTNat j d → @Ne.{1} Nat i j → @Eq.{1} Rat (A i j) ec3963_1608_1_33) ↦ @Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_244 d A) ec3963_1608_1_38) (@Eq.{1} Rat (ec3963_1608_1_250 d A) ec3963_1608_1_38) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_244 d A) ec3963_1608_1_38) (@Eq.{1} Rat (ec3963_1608_1_250 d A) ec3963_1608_1_38)) (@ec3963_1608_1_1 (ec3963_1608_1_244 d A) (ec3963_1608_1_250 d A) (fun (_a : Rat) ↦ @Eq.{1} Rat _a ec3963_1608_1_38) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.det.eq_1 d A))) (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_250 d A) ec3963_1608_1_38) (@Eq.{1} Rat (ec3963_1608_1_249 d (ec3963_1608_1_251 d)) ec3963_1608_1_38) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_250 d A) ec3963_1608_1_38) (@Eq.{1} Rat (ec3963_1608_1_249 d (ec3963_1608_1_251 d)) ec3963_1608_1_38)) (@congrArg.{1, 1} (Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) Prop (ec3963_1608_1_245 d A) (ec3963_1608_1_251 d) (fun (_a : Matrix.{0, 0, 0} (Fin d) (Fin d) Rat) ↦ @Eq.{1} Rat (ec3963_1608_1_249 d _a) ec3963_1608_1_38) (@Matrix.ext.{0, 0, 0} (Fin d) (Fin d) Rat (ec3963_1608_1_245 d A) (ec3963_1608_1_251 d) fun (i j : Fin d) ↦ @Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_257 d A i j) (ec3963_1608_1_256 d i j)) (@Eq.{1} Rat (ec3963_1608_1_257 d A i j) (ec3963_1608_1_258 d i j)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_257 d A i j) (ec3963_1608_1_256 d i j)) (@Eq.{1} Rat (ec3963_1608_1_257 d A i j) (ec3963_1608_1_258 d i j))) (@ec3963_1608_1_1 (ec3963_1608_1_256 d i j) (ec3963_1608_1_258 d i j) (fun (_a : Rat) ↦ @Eq.{1} Rat (ec3963_1608_1_257 d A i j) _a) (@Matrix.one_apply.{0, 0} (Fin d) Rat (instDecidableEqFin d) ec3963_1608_1_9 ec3963_1608_1_29 i j))) (@Decidable.casesOn.{0} (@Eq.{1} (Fin d) i j) (fun (x : Decidable (@Eq.{1} (Fin d) i j)) ↦ @Eq.{1} Rat (ec3963_1608_1_257 d A i j) (ec3963_1608_1_258 d i j)) (ec3963_1608_1_255 d i j) (fun (h : Not (@Eq.{1} (Fin d) i j)) ↦ @ec3963_1608_1_260 d A i j (@Eq.{1} Rat (ec3963_1608_1_257 d A i j) ec3963_1608_1_33) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_257 d A i j) (ec3963_1608_1_258 d i j)) (@Eq.{1} Rat (ec3963_1608_1_257 d A i j) ec3963_1608_1_33)) (@ec3963_1608_1_259 d i j ec3963_1608_1_33 (@Eq.{1} Rat (ec3963_1608_1_257 d A i j)) (@if_neg.{1} (@Eq.{1} (Fin d) i j) (ec3963_1608_1_255 d i j) h Rat ec3963_1608_1_38 ec3963_1608_1_33))) (h₀ (ec3963_1608_1_261 d i) (ec3963_1608_1_252 d i) (ec3963_1608_1_262 d j) (@Fin.isLt d j) fun (h_1 : @Eq.{1} Nat (ec3963_1608_1_261 d i) (ec3963_1608_1_262 d j)) ↦ h (@Fin.ext d i j h_1))) fun (h : @Eq.{1} (Fin d) i j) ↦ @ec3963_1608_1_260 d A i j (@Eq.{1} Rat (ec3963_1608_1_263 d A i j) ec3963_1608_1_38) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Rat (ec3963_1608_1_263 d A i j) (ec3963_1608_1_258 d i j)) (@Eq.{1} Rat (ec3963_1608_1_263 d A i j) ec3963_1608_1_38)) (@ec3963_1608_1_259 d i j ec3963_1608_1_38 (@Eq.{1} Rat (ec3963_1608_1_263 d A i j)) (@if_pos.{1} (@Eq.{1} (Fin d) i j) (ec3963_1608_1_255 d i j) h Rat ec3963_1608_1_38 ec3963_1608_1_33))) (@Eq.ndrec.{0, 1} (Fin d) i (fun (j : Fin d) ↦ @Eq.{1} Rat (ec3963_1608_1_263 d A i j) ec3963_1608_1_38) (h₁ (ec3963_1608_1_254 d i) (ec3963_1608_1_252 d i)) j h))))) (@Eq.mpr.{0} (@Eq.{1} Rat (ec3963_1608_1_249 d (ec3963_1608_1_251 d)) ec3963_1608_1_38) (@Eq.{1} Rat ec3963_1608_1_39 ec3963_1608_1_38) ((by (try delta Rat.semiring); exact (@ec3963_1608_1_1 (ec3963_1608_1_249 d (ec3963_1608_1_248 d (ec3963_1608_1_247 d (ec3963_1608_1_246 d (@MulZeroClass.toZero.{0} Rat (@instMulZeroClassOfSemiring.{0} Rat ec3963_1608_1_13)) ec3963_1608_1_28)))) ec3963_1608_1_39 (fun (_a : Rat) ↦ @Eq.{1} Rat _a ec3963_1608_1_38) (@Matrix.det_one.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Rat Rat.commRing)))) (@Eq.refl.{1} Rat ec3963_1608_1_39))))

@[reducible, expose] noncomputable def ec3963_1608_1_265.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_195.{ec_u} C (ec3963_1608_1_243.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_266.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_182.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M))) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_199.{ec_u} C (ec3963_1608_1_198.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_267.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_183.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M)) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_264.{ec_u} C (ec3963_1608_1_266.{ec_u} C)

@[reducible, expose] noncomputable def ec3963_1608_1_268.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec3963_1608_1_192.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws.{ec_u} C M) :=
  fun (C : Type ec_u) ↦ ec3963_1608_1_203.{ec_u} C (ec3963_1608_1_267.{ec_u} C)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JetTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring the jet estimate

Here we simply transfer the estimate itself to a model. The body is formally
first order; the main work (to come) is in showing this raw transfer gives the right
results about *external* notions of finite tuples, smallness, independence etc.
We also transfer some elementary rules for jets and for `Pair`.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

open ManySortedModel

variable {M : ManySortedModel C}

@[reducible, expose] noncomputable def ec85159_2877_1_0.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_1.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_2 :
    Nat → Nat :=
  @Nat.cast.{0} Nat instNatCastNat

@[reducible, expose] noncomputable def ec85159_2877_1_3.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_4.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_5.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_6.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_7.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_8.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_0.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_9.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_0.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_10.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_0.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_11.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_0.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_12.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_0.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_13 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 384034051398762755478996687) (instOfNatNat (nat_lit 384034051398762755478996687)))

@[reducible, expose] noncomputable def ec85159_2877_1_14 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 370129009567864742959073394) (instOfNatNat (nat_lit 370129009567864742959073394)))

@[reducible, expose] noncomputable def ec85159_2877_1_15 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 370129009567838742803073160) (instOfNatNat (nat_lit 370129009567838742803073160)))

@[reducible, expose] noncomputable def ec85159_2877_1_16 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))

@[reducible, expose] noncomputable def ec85159_2877_1_17 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))

@[reducible, expose] noncomputable def ec85159_2877_1_18.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_7.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_19 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000449) (instOfNatNat (nat_lit 1000114000449)))

@[reducible, expose] noncomputable def ec85159_2877_1_20 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))

@[reducible, expose] noncomputable def ec85159_2877_1_21.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_5.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_22 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000127001206004014004635) (instOfNatNat (nat_lit 1000127001206004014004635)))

@[reducible, expose] noncomputable def ec85159_2877_1_23.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_4.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_24.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_5.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_25 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000109000732001360) (instOfNatNat (nat_lit 1000109000732001360)))

@[reducible, expose] noncomputable def ec85159_2877_1_26.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_6.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_27 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))

@[reducible, expose] noncomputable def ec85159_2877_1_28 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 595495112736654585685582174) (instOfNatNat (nat_lit 595495112736654585685582174)))

@[reducible, expose] noncomputable def ec85159_2877_1_29 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))

@[reducible, expose] noncomputable def ec85159_2877_1_30 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))

@[reducible, expose] noncomputable def ec85159_2877_1_31 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000121000810001487) (instOfNatNat (nat_lit 1000121000810001487)))

@[reducible, expose] noncomputable def ec85159_2877_1_32.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_6.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_33.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_5.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_34 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))

@[reducible, expose] noncomputable def ec85159_2877_1_35.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_3.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_36.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_6.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_37.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_4.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_38.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_8.{ec_u} C (ec85159_2877_1_1.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_39.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.place.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField

@[reducible, expose] noncomputable def ec85159_2877_1_40.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.cost.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField

@[reducible, expose] noncomputable def ec85159_2877_1_41.{ec_u} :
    (C : Type ec_u) → (c : C) → Nat → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (n : Nat) ↦ @Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instNatCastNat n

@[reducible, expose] noncomputable def ec85159_2877_1_42.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_5.{ec_u} C (ec85159_2877_1_23.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_43.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_5.{ec_u} C (ec85159_2877_1_33.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_44.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_6.{ec_u} C (ec85159_2877_1_32.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_45.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_6.{ec_u} C (ec85159_2877_1_26.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_46.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_5.{ec_u} C (ec85159_2877_1_18.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_47.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_4.{ec_u} C (ec85159_2877_1_23.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_48.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_4.{ec_u} C (ec85159_2877_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_49.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85159_2877_1_40.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_50.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_5.{ec_u} C (ec85159_2877_1_21.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_51 :
    Nat :=
  Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))))

@[reducible, expose] noncomputable def ec85159_2877_1_52.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_6.{ec_u} C (ec85159_2877_1_35.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_53.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85159_2877_1_39.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_54.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_8.{ec_u} C (ec85159_2877_1_38.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_55.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_4.{ec_u} C (ec85159_2877_1_52.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_56.{ec_u} :
    (C : Type ec_u) → (x : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) x → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) x → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) x :=
  fun (C : Type ec_u) (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) x) ↦ @Nat.iterate.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) x) Real.exp k

@[reducible, expose] noncomputable def ec85159_2877_1_57.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_5.{ec_u} C (ec85159_2877_1_44.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_58.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_3.{ec_u} C (ec85159_2877_1_53.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_59.{ec_u} :
    (C : Type ec_u) → (x : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x → Real :=
  fun (C : Type ec_u) (x : C) ↦ @OAI.NumberTheory.Transcendence.Arith.height.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) x)

@[reducible, expose] noncomputable def ec85159_2877_1_60.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_4.{ec_u} C (ec85159_2877_1_57.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_61.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_4.{ec_u} C (ec85159_2877_1_55.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_62.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_10.{ec_u} C (ec85159_2877_1_54.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_63.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_54.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_64.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_62.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_62.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_62.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_65.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat.instMulZeroClass))

@[reducible, expose] noncomputable def ec85159_2877_1_66.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_7.{ec_u} C (ec85159_2877_1_61.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_67.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_3.{ec_u} C (ec85159_2877_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_68.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_10.{ec_u} C (ec85159_2877_1_62.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_69.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_62.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_62.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_64.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_70.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_68.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_68.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_68.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_71.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_3.{ec_u} C (ec85159_2877_1_67.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_72.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_3.{ec_u} C (ec85159_2877_1_66.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_73.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.semiring)))

@[reducible, expose] noncomputable def ec85159_2877_1_74.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_10.{ec_u} C (ec85159_2877_1_68.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_75.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_68.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_68.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_70.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_76.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_68.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_68.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_70.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_77.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_74.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_74.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_74.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_78.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_5.{ec_u} C (ec85159_2877_1_72.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_79.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_74.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_74.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_80.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_8.{ec_u} C (ec85159_2877_1_74.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_81.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_74.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_74.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_77.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_82.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_74.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_74.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_77.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_83.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_2877_1_80.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_84.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_80.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_2877_1_80.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_85.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_80.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_80.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_80.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_86.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_2877_1_80.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_87.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_2877_1_80.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_88.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_2877_1_80.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_89.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instAdd) a b

@[reducible, expose] noncomputable def ec85159_2877_1_90.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instMul) a b

@[reducible, expose] noncomputable def ec85159_2877_1_91.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_87.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_92.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_83.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_93.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_84.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_94.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_83.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_95.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_84.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_96.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_80.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_97.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_12.{ec_u} C (ec85159_2877_1_80.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_98.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_80.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_85.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_99.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_92.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_100.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_94.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_101.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_94.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_102.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_80.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_85.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_103.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_2877_1_97.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_104.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_2877_1_97.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_105.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_97.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_97.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_2877_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_106.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_97.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_97.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_107.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_2877_1_21.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (ec85159_2877_1_21.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_87.{ec_u} C (ec85159_2877_1_21.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_108.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c → Nat → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (k : Nat) ↦ @HPow.hPow.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@instHPow.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat (@NPow.toPow.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@Monoid.toNPow.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat.instMonoid))) a k

@[reducible, expose] noncomputable def ec85159_2877_1_109.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_110.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HDiv.hDiv.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@DivInvMonoid.toDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instDivInvMonoid)) a b

@[reducible, expose] noncomputable def ec85159_2877_1_111.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_112.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_113.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_12.{ec_u} C (ec85159_2877_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_114.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_9.{ec_u} C (ec85159_2877_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_115.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_8.{ec_u} C (ec85159_2877_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_116.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_111.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_117.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_109.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_118.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_111.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_119.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_109.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_120.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_115.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_2877_1_115.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_121.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_115.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_2877_1_115.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_122.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_2877_1_115.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_123.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_113.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_113.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_113.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_124.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_114.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_114.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_114.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_125.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_2877_1_115.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_126.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_120.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_127.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_125.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_128.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_125.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_129.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_125.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_130.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_11.{ec_u} C (ec85159_2877_1_114.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_131.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_11.{ec_u} C (ec85159_2877_1_113.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_132.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_114.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_114.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_124.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_133.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_114.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_114.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_124.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_134.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_113.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_113.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_123.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_135.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_113.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_113.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_123.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_136.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_113.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_113.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_123.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_137.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_2877_1_131.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_138.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_2877_1_131.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_139.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_131.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_2877_1_131.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_140.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_130.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_130.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_130.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_141.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_139.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_142.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_130.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_143.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_139.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_144.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_137.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_145.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_139.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_146.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_137.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_147.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_137.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_148.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_137.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_149.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_12.{ec_u} C (ec85159_2877_1_130.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_150.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_148.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_151.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_130.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_140.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_152.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_130.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_140.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_153.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_2877_1_149.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_154.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_149.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_149.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_149.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_155.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_149.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec85159_2877_1_149.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_156.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_149.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_2877_1_149.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_157.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_2877_1_149.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_158.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_149.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_149.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_149.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_2877_1_149.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_159.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_156.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_160.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_153.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_161.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_149.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_162.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_156.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_163.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_153.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_164.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_153.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_165.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_153.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_166.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_9.{ec_u} C (ec85159_2877_1_149.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_167.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_21.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (ec85159_2877_1_21.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_148.{ec_u} C (ec85159_2877_1_21.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_168.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_149.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_154.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_169.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_149.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_154.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_170.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_160.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_171.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_149.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_154.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_172.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_163.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_173.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_2877_1_50.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (ec85159_2877_1_50.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_138.{ec_u} C (ec85159_2877_1_50.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_174.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_166.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_166.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_166.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_175.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_2877_1_21.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (ec85159_2877_1_21.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_157.{ec_u} C (ec85159_2877_1_21.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_176.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_74.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_82.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_68.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_177.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_23.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (ec85159_2877_1_23.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_163.{ec_u} C (ec85159_2877_1_23.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_178.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_87.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) ec85159_2877_1_29 (ec85159_2877_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_179.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_2877_1_47.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (ec85159_2877_1_47.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_157.{ec_u} C (ec85159_2877_1_47.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_180.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (ec85159_2877_1_24.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_166.{ec_u} C) (ec85159_2877_1_24.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_181.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_0.{ec_u} C (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_182.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_166.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_174.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_24.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_183.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_166.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_174.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_24.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_184.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_166.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_174.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_24.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_185.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_166.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_174.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_24.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_186.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_2877_1_181.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_187.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_2877_1_181.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_181.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_188.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_181.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_181.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_181.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_189.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_2877_1_181.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_181.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_190.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_181.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_181.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_188.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_191.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_181.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_181.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_188.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_192.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_187.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_193.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_181.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_181.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_188.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_194.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_189.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_195.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_8.{ec_u} C (ec85159_2877_1_181.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_196.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_181.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_193.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_197.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_181.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_188.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_198.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_181.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_190.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_199.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_181.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_191.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_200.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_2877_1_195.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_201.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_2877_1_195.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_202.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_195.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_195.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_195.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_2877_1_195.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_203.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_195.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_2877_1_195.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_204.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_195.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_195.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_195.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_205.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_181.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_181.{ec_u} C)) (ec85159_2877_1_24.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_188.{ec_u} C (ec85159_2877_1_24.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_206.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_203.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_207.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_195.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_195.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_208.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_201.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_209.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_195.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_210.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_40.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)) (ec85159_2877_1_40.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_187.{ec_u} C (ec85159_2877_1_40.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_211.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_8.{ec_u} C (ec85159_2877_1_195.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_212.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_0.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end


