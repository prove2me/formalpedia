-- Prove2me | Definitions.hex_78.hex_f9.Def_OAIQ844VE048
-- name    : OAIQ844VE048
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:58:10.677501+00:00
-- url     : https://prove2.me/theorems/78f96d4d-5918-5af3-806b-48959baaae9f
-- title:
--   Definitions bundle OAIQ844VE048 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 238 declarations of OpenAI's Lean: 27 definitions, 5 inductive types or structures, 1 instance and 205 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_injective`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Priced`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.samples`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.price`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.slack`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.upgrade`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sector`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.mask`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.piece`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.sample`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.sect`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.Label`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Good`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Tight`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.overhead`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.shPrice`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.weight`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Done`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Ready`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.mul`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.pi`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.pow`, `OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.price`, `OAI.NumberTheory.Transcendence.Tensor.Rate`, `OAI.NumberTheory.Transcendence.Tensor.Width`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_ManySortedModel_TupleTransfer`, `ExtendedRiemannHypothesis_Price_BlockRestrictions`, `ExtendedRiemannHypothesis_Price_Direct`, `ExtendedRiemannHypothesis_Price_Envelope_Close`, `ExtendedRiemannHypothesis_Price_Envelope_Relay`, `ExtendedRiemannHypothesis_Price_Height_Amp`, `ExtendedRiemannHypothesis_Price_Height_Arithmetic`, `ExtendedRiemannHypothesis_Price_Height_Obstruction`, `Transcendence_PeriodRelations_Score_Basic`, `Transcendence_PeriodRelations_Score_Sectors`, `Transcendence_Schanuel_TensorHeight_Obstruction`, `Transcendence_Tensor_Diagonal_SeparatorBlock`, `Transcendence_Tensor_Dual_Symmetric`, `Transcendence_Tensor_Flat_Geometry`, `Transcendence_Tensor_Flat_Mask`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Flat_Upgrade`, `Transcendence_Tensor_Layout_Restrictions`, `Transcendence_Tensor_Price`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Price_Power`, `Transcendence_Tensor_Price_Sums`, `Transcendence_Tensor_Price_Width`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE020`, `OAIQ844VE022`, `OAIQ844VE023` and `OAIQ844VE024` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE076` and `OAIQ844VE078`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Image
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_dd.hex_59.Def_OAIQ844VE020
import Definitions.hex_f1.hex_2b.Def_OAIQ844VE022
import Definitions.hex_6f.hex_3b.Def_OAIQ844VE023
import Definitions.hex_92.hex_3b.Def_OAIQ844VE024

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_TupleTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of finite tuples

For a fixed type family `A`, a single event identifies external finite tuples
in `M.ty A` with internal lists of standard length, uniformly in the length.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (A B : Fam C)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def list_injective : Event fun M : ManySortedModel C => Function.Injective (M.list (A := A)) := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))))))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @Function.Injective (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom
    (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))))))) fun (x : C) (x_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (x_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (x_3 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (x_4 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) ↦ @List.cons.inj (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) x_1 x_2 x_3 x_4)
  (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))))))
    (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @Function.Injective (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387)
    (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))))) (@of_eq_true (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 a_2) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)))) (@Eq.trans Prop (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 a_2) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)))) (∀ (a : C), True) True (@forall_congr C (fun (a : C) ↦ ∀ (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 a_2) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)))) (fun (a : C) ↦ True) fun (c : C) ↦ @Eq.trans Prop (∀
    (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a a_1) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c), True) True (@forall_congr (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ ∀ (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a a_1) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ True) fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ @Eq.trans Prop (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x a) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), True) True (@forall_congr (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x a) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))))
    (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ True) fun (arg : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @Eq.trans Prop (Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (Not False) True (@congrArg Prop Prop (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) False Not (@eq_false' (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) fun (h : @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) ↦ @False.elim False (@noConfusion_of_Nat (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.ctorIdx (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) h))) not_false_eq_true) (implies_true (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (implies_true (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) (implies_true C))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun
    (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @Function.Injective (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))))) (@of_eq_true (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 a_2))) (@Eq.trans Prop (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 a_2))) (∀ (a : C), True) True (@forall_congr C (fun (a : C) ↦ ∀ (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 a_2))) (fun (a : C) ↦ True) fun (c : C) ↦ @Eq.trans Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))
    (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a a_1))) (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c), True) True (@forall_congr (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ ∀ (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a a_1))) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ True) fun (y : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ @Eq.trans Prop (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y a))) (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), True) True (@forall_congr (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y a))) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ True) fun (arg : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @Eq.trans Prop (Not (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))
    (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg))) (Not False) True (@congrArg Prop Prop (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg)) False Not (@Eq.trans Prop (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg)) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) False (@propext (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg)) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) (@List.nil_eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg))) (@eq_false' (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) fun (h : @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))
    (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) ↦ @False.elim False (@noConfusion_of_Nat (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.ctorIdx (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) y arg) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) h)))) not_false_eq_true) (implies_true (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (implies_true (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) (implies_true C))))
      (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat
    (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792)
    (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))))))
    (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @Function.Injective (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A)))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))))) M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom
    (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))))) M) (ticket_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat
    (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))))))) M) ⦃l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)⦄ ↦
        @List.rec (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (fun ⦃l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)⦄ ↦ ∀ ⦃a₂ : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)⦄, @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A l) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A a₂) → @Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) l a₂) (fun ⦃a₂ : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)⦄ ↦ @List.casesOn (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (fun (x : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A x) → @Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) x) a₂ (fun (x : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) ↦ @rfl (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) fun (y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (h : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) ↦ @False.elim (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys)) (ticket y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys) (@Eq.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A y ys)) (@Eq.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) _a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_nil C M A)) h))))
          (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (ih : ∀ ⦃a₂ : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)⦄, @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A a₂) → @Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) xs a₂) ⦃a₂ : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)⦄ ↦
            @List.casesOn (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (fun (x_1 : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A x_1) → @Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs) x_1) a₂ (fun (h : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) ↦ @False.elim (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (ticket_1 x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@Eq.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) _a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A x xs)) (@Eq.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_nil C M A)) h)))) fun (y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (h : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) ↦
              have hh := ticket_2 x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys) (@Eq.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A y ys)) (@Eq.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) _a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A x xs)) h));
              @And.casesOn (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x y) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (fun (x_1 : And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x y) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))) ↦ @Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys)) hh fun (left : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x y) (h' : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) ↦ @Eq.ndrec (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (fun (y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) → @Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys)) (fun (h : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))) ↦ @Eq.mpr (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x ys)) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x ys) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x ys)) (@id (@Eq Prop (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x ys)) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x ys) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x ys))) (@congrArg (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) Prop xs ys (fun (_a : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x _a) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x ys)) (@ih ys h'))) (@Eq.refl (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x ys))) y left (@Eq.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A y ys)) (@Eq.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) _a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) y ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A x xs)) h)))
          l))))

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Price
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor price bounds

We use a **synthetic supply** predicate `TP` for tensor price upper bounds,
rather than committing to a particular dual price function.

Roughly, `TP L T p` means that tensor powers can be supplied by short sums of
wire networks at asymptotic cost at most `p` per copy. This is deliberately a
weak requirement. Each summand can have its own wires, cost allocation,
auxiliary sites and local tensors. Restrictions are exact but the magnitudes
and fields of definition of coefficients are not controlled.

This module defines the predicate and associated data. Rules (including
sharp sum bounds) and obstructions are developed separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X : Type}

variable [Dist S]

/-- Upper bound on price per bit to share a label among sites in `A`. -/
structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))

end Monoid

variable [CommSemiring K]

/-! ## Restriction calculus -/

theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]

theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)

/-! ## Multiplexing restrictions -/

/--
If every `U i` is a restriction of the same resource `T`, we can restrict
`T` tensored with a shared control index to the sum.
The control is only needed on the supports of the two layouts.
-/
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · -- The kernels are scalar.
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_BlockRestrictions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharing versus blocks: integral versions

A shared control label permits us to combine restrictions by multiplexing.
In the other direction, if disjoint blocks can yield a common resource,
we can restrict their sum to obtain it tensored with a shared label.

Modified ports from
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` (`res_sum_shared`)
and `OAI.NumberTheory.Transcendence.Tensor.Flat.Profile` (`Block.extract`);
see those sources for further credits.
Main modification: keep the restricting kernels over a coefficient subring.
-/

noncomputable section

variable {X Y I S K : Type} [CommRing K] {R : Subring K}
  [Finite X] [Fintype I]

open OAI.NumberTheory.Transcendence.Tensor

variable {s : Finset S} {L : Layout S X} {M : Layout S Y}

/-- Multiplex integral restrictions of blocks to a common tensor. -/
lemma OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock.extract
    {T : I → X → K} {U : Y → K} (ht : OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e)
    (h : ∀ j, L.IRes R (T (e j)) M U) :
    L.IRes R (∑ i, T i) (M.prod (Layout.shared (Subtype.val : s → S) J))
      (tmul U (shared s J K)) := by
  classical
  let := Fintype.ofFinite X
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  -- Local detector of block e(j), used to mask the kernel for output j.
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ T (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- On block i, we only output j if e(j)=i, at each site.
  have zero (i) (a : s) (hi : i ≠ e (f a)) :
      T i x * (↑(∏ c, k c (x, y, f)) : K) = 0 := by
    by_cases hx : T i x = 0
    · rw [hx, zero_mul]
    have : k a (x, y, f) = 0 := by
      refine OAI.ite_eq_right ?_
      rintro ⟨z, r, hz⟩
      exact hi (ht _ a.property _ _ _ _ r hx hz)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) this, Subring.coe_zero, mul_zero]
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : T (e (f b)) x = 0
    · simp [hx]
    rw [hprod, ← Finset.prod_attach]
    congr 2
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [OAI.ite_eq_left (show P a x (f a) from heq.symm ▸
      (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a :=
      not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

/-! ## Wires -/

namespace Wires

theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))

theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

/-! ## Exact supply -/

theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩

theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩

theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩

theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)

theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)

theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z

theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha

theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)

/-! ## Short sums -/

theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

namespace ShortSupply

theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero] <;> positivity, fun i => i.elim, by simp⟩

theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩

theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)

theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

end ShortSupply

/-! ## Tensor price upper bounds -/

theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))

theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp

theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp

theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp

namespace TP

theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h

theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : _root_.OAI.NumberTheory.Transcendence.Tensor.tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..

theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp

theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)

theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)

theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : _root_.OAI.NumberTheory.Transcendence.Tensor.tpow (fun x => T x * T' x) n = fun x => _root_.OAI.NumberTheory.Transcendence.Tensor.tpow T n x * _root_.OAI.NumberTheory.Transcendence.Tensor.tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)

/-- Sum out a whole index, at no extra cost. -/
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)

end TP

namespace Width

variable {A B : Set S}

theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))

theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X

end Width

/-- If all summands are restrictions of a common resource, add them by
sharing a control index. -/
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Price_Power
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taking roots of price upper bounds

If a block (tensor power) is a sum of terms with price bounds, the
`ShortSupply` witnesses for those terms combine over repetitions of the
block. In the log-cardinality rate we need only pay an additional
`bits`(index set) per block. In particular we have a price upper bound
if blocks give arbitrarily good rates with o(block length) additional
bits.

The bookkeeping uses `Rate`: supplies along affine lines with arbitrary
fixed overhead in cost and log-cardinality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}

namespace ShortSupply

theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]

theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]

theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)

theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))

end ShortSupply

def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)

theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩

/-- Supply along any slope pair on a finite initial segment. -/
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)

theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)

theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)

theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl

/-- Pool equal letters of a word together for supply estimates. -/
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))

theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)

/-- An upper bound from arbitrarily good growing blocks. -/
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Price_Sums
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding price bounds

Expand a block power of a sum and group the words by type. Within one type
the terms are restrictions of a common resource (in fact permutations), so
we can use `TP.sum_res`. This charges width times the log of the type class
size. There are just subexponentially many types, so the block criterion lets
us combine without further loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

variable {S X : Type} [Dist S] {L : Layout S X}

variable [Finite X] {w p q : ℝ}

/-- Assign each summand a length. Pay width times length. -/
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm

/-- Uniform sum bound. -/
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

namespace Profile

variable (v : Profile) {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

/-! ### Selector scaling -/

def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)

def overhead (s : Finset Plane) := v.shPrice s Bool

lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..

lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared, Finset.prod_boole, funext_iff]

  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl

lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]

lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]

  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]

lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))

lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)

lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h

/-! ### Direct sum -/

omit [Nonempty X] [Finite Y] [Nonempty Y] in
/-- If several disjoint summands yield a common resource, the direct sum
yields it tensored with a selector: at each site use block membership to
multiplex restrictions. -/
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0

  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine ite_eq_right ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [ite_eq_left (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]

end Profile

/-! ### Dropping labels -/

section

variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}

namespace Push

variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}

lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]

lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have : Nonempty (↥s) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (x ⟨_, ha⟩, x ⟨_, hb⟩)), wire_mul]

lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split

    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp

end Push
end

namespace Profile

variable (v : Profile) {s t : Finset Plane}

lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (ite_eq_left
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]

lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)

/-! ### TP upper bound -/

/-- Paying at most the cost of wires. -/
def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b

/-- Paying the cost of wires. -/
def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b

lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))

variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}

lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le

lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]

  refine Finset.prod_le_prod (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))

lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring

/-! ### FlatTest : exactly the tight profiles -/

end Profile

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Direct
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}

omit [Finite X] [Fintype I] in
lemma word_block {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) (n : ℕ) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))

/-- Lower bound on direct sums, from the corresponding lower bound on
shared labels. -/
lemma le_block_of_shared (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      ↑(w * Real.log (Fintype.card J)) ≤
        p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K))
    {L : Layout S X} (hL : L.supp ⊆ s) {T : I → X → K} (hb : IsBlock s L T) :
    soft w (fun i => p.val L (T i)) ≤ p.val L (∑ i, T i) := by
  classical
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  -- Conversely in the direct-sum case the power can produce any word
  -- plus corresponding shared label, so covers each type budget.
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [pot, soft_empty]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans (add_le_add le_rfl (hsh (Fiber a))) ?_
  rw [← p.val_tmul]
  have hLn := (L.supp_pow n).trans hL
  exact p.val_le_of_ires p.integral_bot ((word_block hb n).extract hs hLn hLn
    Subtype.val Subtype.val_injective fun g =>
      word_ires _ L T (g.property.trans f.property.symm))

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Flat_Geometry
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width geometry for the polygon argument

We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.

Here: to add a new point of maximal norm we can always do this,
in a controlled number of steps. Argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open _root_.MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

variable {s : Finset Plane}

lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) :
      D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))

    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2 * Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall

/-! ### Cap construction -/

lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha

  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)

namespace Frame

variable (k : Frame s)

lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)

    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)

end Frame

/-- Add an exposed point in at most one step per old point. -/
theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Dual_Symmetric
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span compression for symmetric tensors; Zariski price lemma

Tensors here are just arrays of coefficients indexed by words. We need
the usual facts on symmetric tensors (invariants, not coinvariants):
dimension grows polynomially with degree, and they are spanned by pure
powers over an infinite field.

This gives span compression, and the Zariski price lemma via the block
criterion. We use the Zariski power-span argument from the November
release of OpenAI, and the same histogram idea as in
`OAI/LinearAlgebra/SpectralBooks/PowerSpanDimension.lean`, here for general
symmetric tensors (not necessarily presented as combinations of pure powers).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor

variable {I K : Type} {n : ℕ}

open Filter

variable [Finite I]

variable {S : Type} [Dist S]

/-- Price sublevels are Zariski closed. -/
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Price_Width
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharing at half the perimeter

A common variable on the vertices of a polygon can be supplied at cost
(half the perimeter) times its size in bits. Our proof goes through
a simple wire *degeneration*.

Amplify and break the variable into (intercept, slope). Choose one closing
edge and send slope across that edge. On the remaining path, on edge j send
"intercept + j * slope". This by itself would admit inconsistent choices of
the variable; to repair it, penalize the square of the deviation of the slope
read at each vertex from the closing-edge slope. The *total* penalty can be
priced into local factors by telescoping (thus no need to communicate the
closing-edge slope to everyone). In the limit only the diagonal survives.

We expose here the resulting `Width` API, including the important case of
a triangle. We also provide the `Band` API for simple network upper
bounds via delivering information to a site.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical

/-! ### Sharing restrictions -/

/-- Use sharing on a bigger set of sites (carried as the image of `f`). -/
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)

/-- Relabel injection. -/
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])

theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind

theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)

/-! ### Specializing a Laurent weighting -/

theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]

/-! ### Intercept-slope construction -/

namespace SharingCycle

variable {n q : ℕ}

variable (f : Fin (n+1) → S)

theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)

theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]

theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]

theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last

theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]

end SharingCycle

/-! ### Amplification -/

variable {n : ℕ}

open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)

  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))

  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]

/-! ### Short polygons -/

theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]

/-! ### Band: delivering data to a site

For network upper bounds where a site requires several inputs at once and
indices are moved among sites.
-/

/-! ### Finiteness and closedness -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Flat_Mask
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The diagonal mask

To add one point `c` to a shared label, at the same time we want to
extract an independent wire between `a` and `b` (two existing points).
Think of the mask as having five ports: at `a` an old label value
and a wire endpoint, similarly at `b`, at `c` the new label value.

When the two old labels agree, it tests that the new one also agrees,
and that wire endpoints agree. We allow arbitrary Boolean values of
the mask otherwise.

We prove an economical realization: encode ports by integer vectors.
Use a linear and a quadratic constraint, each a zero-sum of functions of
local data. Quadratic testing forces a squared norm to vanish.
Via finite Fourier expansion, pay asymptotically at most
the triangle cost times bits.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

namespace Cap

lemma tp_zero_sum {X G : Type} [AddCommGroup G] [Fintype G]
    {L : Layout Plane X} {a b c : Plane} {f g h : X → G}
    (ha : L.At a f) (hb : L.At b g) (hc : L.At c h) :
    TP L (fun x => if f x + g x + h x = 0 then 1 else 0) (perim3 a b c * bits G) := by
  let M := Layout.triple a b c G
  have sub : M.supp ⊆ ({a, b, c} : Set Plane) :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))))
  let t (ψ : AddChar G ℂ) (x : G × G × G) := ψ (x.1 + x.2.1 + x.2.2)
  have ht (ψ) : TP M (t ψ) 0 := by
    have h₁ : M.At a (fun x => ψ x.1) := fun _ _ r => congrArg ψ (r.1 rfl)
    have h₂ : M.At b (fun x => ψ x.2.1) := fun _ _ r => congrArg ψ (r.2.1 rfl)
    have h₃ : M.At c (fun x => ψ x.2.2) := fun _ _ r => congrArg ψ (r.2.2 rfl)
    exact (((h₁.pure.mul h₂.pure).mul h₃.pure).congr (fun x => by
      simp only [t, AddChar.map_add_eq_mul])).tp

  have wt := (TP.sum ((Tensor.width_triangle a b c).subset sub) ht).smul (Fintype.card G : ℂ)⁻¹
  rw [zero_add, show bits (AddChar G ℂ) = bits G by rw [bits_eq, bits_eq, AddChar.card_eq]] at wt
  have hl : L.Local M (fun x => (f x, g x, h x)) :=
    ha.local_atom.prod (hb.local_atom.prod hc.local_atom)
  refine (wt.pull hl).congr (fun x => ?_)
  simp [t, AddChar.sum_apply_eq_ite]

/-- A Boolean mask priced at `p` when applied in any ambient format. -/
structure Mask (a b c : Plane) (I : Type) (p : ℝ) where
  test : I → I → I → I → I → Prop
  diag (h u v g) : test h u h v g ↔ g = h ∧ u = v
  tp {X : Type} {L : Layout Plane X} {h₁ u h₂ v g : X → I}
      (hh₁ : L.At a h₁) (hu : L.At a u)
      (hh₂ : L.At b h₂) (hv : L.At b v)
      (hg : L.At c g) :
    TP L (fun x => if test (h₁ x) (u x) (h₂ x) (v x) (g x) then 1 else 0) p

namespace Code

variable {k m : ℕ}

lemma exists_mask (a b c : Plane) [NeZero m] {I : Type} (e : I ↪ Vec k m)
    {p : ℝ} (hp : perim3 a b c * bits (Group' k m) ≤ p) :
    Nonempty (Mask a b c I p) := by
  refine ⟨{ test := fun h u h' v g => left (e h) (e u) + right (e h') (e v) + top (e g) = 0
            diag := fun h u v g => by simp [diag]
            tp := ?_ }⟩
  intro X L h u h' v g hh hu hh' hv hg
  have hl : L.At a (fun x => left (e (h x)) (e (u x))) :=
    fun x y r => by dsimp; rw [hh x y r, hu x y r]
  have hr : L.At b (fun x => right (e (h' x)) (e (v x))) :=
    fun x y r => by dsimp; rw [hh' x y r, hv x y r]
  exact (tp_zero_sum hl hr (hg.then_apply (fun z => top (e z)))).mono hp

end Code

theorem eventually_mask (a b c : Plane) (I : Type) [Finite I] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Mask a b c (Fin n → I) ((perim3 a b c * bits I + ε) * n)) := by
  let := Fintype.ofFinite I
  let d := Fintype.card I
  have hd : 0 < d := Fintype.card_pos
  let w := perim3 a b c
  have hw : 0 ≤ w := by unfold w perim3; positivity
  have hb := bits_nonneg I
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * w * bits I / ε)
  have hkp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
  let C := Real.logb 2 (4 ^ k * (k + 1 : ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * w * (C + (k + 2:ℝ) * bits I)/ε))] with n hn
  let m := d ^ (n / k + 1)
  have : NeZero m := ⟨(pow_pos hd _).ne'⟩
  obtain ⟨e⟩ : Nonempty ((Fin n → I) ↪ Code.Vec k m) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Code.Vec
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold m
    rw [← pow_mul, add_mul, one_mul]
    exact Nat.pow_le_pow_right hd (Nat.lt_div_mul_add hkp).le

  apply Code.exists_mask a b c e
  refine (mul_le_mul_of_nonneg_left Code.bits_group hw).trans ?_
  have hm : Real.logb 2 m = (↑(n / k : ℕ) + 1) * bits I := by
    unfold m d
    rw [Nat.cast_pow, Real.logb_pow, bits_eq, Nat.cast_add, Nat.cast_one]
  rw [hm]
  change w * (C + _) ≤ (w * bits I + ε) * n
  have hn' : ↑(n / k : ℕ) * (k:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  linarith only [(div_le_iff₀ he).mp hn,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hk).le (Nat.cast_nonneg (n / k)),
    mul_le_mul_of_nonneg_right hn' he.le,
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hw hb)]

end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Flat_Upgrade
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upgrade to wires

An asymptotically lossless relaying procedure on powers of tensors.
We show that the price of labels in a tight profile is given exactly
by mean width. Crucially, the relay uses integral coefficients with
controlled magnitude, so we can later transport mesh obstructions
with acceptable tolerances.

The atomic step is a cap (see Geometry and Mask): add a site to
a label and simultaneously extract a wire, paying the change in
prescribed cost via TP.

To upgrade, add two sufficiently far opposite points then drop the
original label sites, leaving only wires. This suffices by geometry
of width in the plane.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

namespace Reso

variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]

def mul (A B : Reso) : Reso where
  X := A.X × B.X
  L := A.L.prod B.L
  T := tmul A.T B.T

def pi (f : J → Reso) : Reso where
  X := ∀ i, (f i).X
  L := Layout.pi (fun i => (f i).L)
  T := tpi (fun i => (f i).T)

abbrev pow (A : Reso) (n : ℕ) := pi fun _ : Fin n => A
def price (v : Profile) (A : Reso) := v.ρ A.L A.T

/-- A linear relay with TP budget and amplification bound, both in bits. -/
structure Relay (A B : Reso) (p b : ℝ) where
  k : A.X × B.X → ℂ
  int (z) : k z ∈ ints
  budget : TP (A.L.prod B.L) k p
  amp (x) : ∑ y, ‖k (x, y)‖ ≤ 2 ^ b
  send (y) : ∑ x, A.T x * k (x, y) = B.T y

abbrev Gives (A B : Reso) (p b : ℝ) := Nonempty (Relay A B p b)

namespace Gives

lemma mono (h : A.Gives B p b) (hp : p ≤ q) (hb : b ≤ c) : A.Gives B q c :=
  ⟨⟨_, h.some.int, h.some.budget.mono hp, fun x => (h.some.amp x).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb), h.some.send⟩⟩

lemma push (h : Push A.L A.T B.L B.T) : A.Gives B 0 0 := by
  obtain ⟨f, hf, e⟩ := h.formula
  refine ⟨⟨_, ?_, (Layout.pure_eq (hf.comp (A.L.local_fst B.L)) (A.L.local_snd B.L)).tp,
    ?_, fun y => (e y).symm⟩⟩
  · intro z; split <;> simp
  · intro x; simp [apply_ite norm]

lemma equiv (e : A.X ≃ B.X) (he : A.L.Local B.L e) (eq : ∀ x, A.T x = B.T (e x)) :
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  ⟨push ⟨e, he, fun g => Fintype.sum_equiv e _ _ (fun x => by rw [eq])⟩,
   push ⟨e.symm, he.symm, fun g => Fintype.sum_equiv e.symm _ _ (fun y => by rw [eq (e.symm y), e.apply_symm_apply])⟩⟩

lemma refl (A : Reso) : A.Gives A 0 0 := push ⟨id, A.L.local_id, fun _ => rfl⟩

lemma price_le (h : A.Gives B p b) {v : Profile} (hv : v.Good) :
    B.price v ≤ A.price v * 2 ^ p := by
  obtain ⟨r⟩ := h
  unfold price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.tp r.budget) (v.nonneg ..))
  rw [← v.mul]
  apply v.mono
  have hs : (B.L.prod A.L).Local (A.L.prod (A.L.prod B.L))
      (fun z => (z.2, z.2, z.1)) := fun _ _ _ e => ⟨e.2, e.2, e.1⟩
  simpa only [mul_one, tmul_apply, r.send] using Layout.res_pull_contract (tmul A.T r.k) hs
    ((B.L.prod A.L).pure_const 1)

lemma sum_amp (r : Relay A B p b) (f : A.X → ℂ) :
    ∑ y, ‖∑ x, f x * r.k (x, y)‖ ≤ (∑ x, ‖f x‖) * 2 ^ b := by
  refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ => ?_)
  simp only [norm_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (r.amp x) (norm_nonneg _)

lemma trans (h : A.Gives B p b) (g : B.Gives C q c) :
    A.Gives C (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  refine ⟨⟨fun z => ∑ y, r.k (z.1, y) * s.k (y, z.2), fun z => sum_mem fun _ _ =>
    mul_mem (r.int _) (s.int _), ?_, fun x => ?_, fun z => ?_⟩⟩
  · have he : ((A.L.prod C.L).prod B.L).Local ((A.L.prod B.L).prod (B.L.prod C.L))
        (fun x => ((x.1.1, x.2), x.2, x.1.2)) :=
      fun _ _ _ e => ⟨⟨e.1.1, e.2⟩, e.2, e.1.2⟩
    exact ((r.budget.tmul s.budget).pull he).contract
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact (sum_amp s (fun y => r.k (x, y))).trans
      (mul_le_mul_of_nonneg_right (r.amp x) (by positivity))
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, r.send, s.send]

lemma pre (h : B.Gives C p b) (g : A.Gives B 0 0) : A.Gives C p b := by
  simpa using g.trans h
lemma post (h : A.Gives B p b) (g : B.Gives C 0 0) : A.Gives C p b := by
  simpa using h.trans g

lemma mul {D : Reso} (h : A.Gives B p b) (g : C.Gives D q c) :
    (A.mul C).Gives (B.mul D) (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  have he : ((A.L.prod C.L).prod (B.L.prod D.L)).Local ((A.L.prod B.L).prod (C.L.prod D.L))
      (fun x => ((x.1.1, x.2.1), x.1.2, x.2.2)) :=
    fun _ _ _ e => ⟨⟨e.1.1, e.2.1⟩, e.1.2, e.2.2⟩
  unfold Reso.mul
  refine ⟨⟨_, fun _ => mul_mem (r.int _) (s.int _), (r.budget.tmul s.budget).pull he,
    fun x => ?_, fun z => ?_⟩⟩
  · simp only [Fintype.sum_prod_type, norm_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (r.amp _) (s.amp _) (by positivity) (by positivity)
  · simp only [Fintype.sum_prod_type, tmul_apply, ← r.send, ← s.send]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma carry (h : A.Gives B p b) (C : Reso) : (A.mul C).Gives (B.mul C) p b := by
  simpa using h.mul (refl C)

lemma pi {f g : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Gives (g i) (P i) (S i)) :
    (Reso.pi f).Gives (Reso.pi g) (∑ i, P i) (∑ i, S i) := by
  let r i := (h i).some
  have he : ((Reso.pi f).L.prod (Reso.pi g).L).Local
      (Layout.pi (fun i => (f i).L.prod (g i).L)) (fun x i => (x.1 i, x.2 i)) :=
    fun _ _ _ e i => ⟨e.1 i, e.2 i⟩
  unfold Reso.pi at *
  refine ⟨⟨_, ?_, (TP.tpi (fun i => (r i).budget)).pull he, fun x => ?_, fun z => ?_⟩⟩
  · exact fun _ => prod_mem fun i _ => (r i).int _
  · simp only [tpi_apply, norm_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    rw [← Fintype.prod_sum (fun i y => ‖(r i).k (x i, y)‖)]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => (r i).amp _
  · simp only [tpi_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (f i).T x * (r i).k (x, z i))]
    exact Finset.prod_congr rfl fun i _ => (r i).send _

lemma pow0 (h : A.Gives B 0 0) (n : ℕ) : (A.pow n).Gives (B.pow n) 0 0 := by
  simpa using pi (fun _ : Fin n => h)

lemma fold_mul (A B : Reso) (n : ℕ) :
    ((A.pow n).mul (B.pow n)).Gives ((A.mul B).pow n) 0 0 := by
  refine (equiv (A := (A.mul B).pow n) (B := (A.pow n).mul (B.pow n))
    (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩) ?_).2
  exact fun x => Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun i => A.T (x i).1) (g := fun i => B.T (x i).2)

end Gives

/-! ### Reduction to wires -/

/-- A fixed choice for the upgraded target: a robust target
priced exactly by any tight profile. -/
def Done (A : Reso) (p : ℝ) : Prop :=
  IsTarget A.L A.T p ∧ ∀ v : Profile, v.Tight → A.price v = 2 ^ p

/-- Upgradable to wires with the specified amplification budget. -/
def Ready (A : Reso) (p b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B q, Done B q ∧
    ∀ᶠ n : ℕ in atTop, (A.pow n).Gives (B.pow n) ((q - p + ε) * n) (b * n)

lemma price_mul (A B : Reso) (v : Profile) : (A.mul B).price v = A.price v * B.price v :=
  v.mul A.L B.L A.T B.T

lemma price_pow (A : Reso) (v : Profile) (n : ℕ) : (A.pow n).price v = A.price v ^ n :=
  v.pow A.L A.T n

lemma Done.mul (h : A.Done p) (g : B.Done q) : (A.mul B).Done (p + q) :=
  ⟨h.1.prod g.1, fun v hv => by rw [price_mul, h.2 v hv, g.2 v hv,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]⟩

namespace Ready

lemma mono (h : A.Ready p b) (hp : q ≤ p) (hb : b ≤ c) : A.Ready q c := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h ε he
  exact ⟨B, r, hr, g.mono (fun _ hn => hn.mono (by gcongr) (by gcongr))⟩

lemma closed (h : ∀ ε : ℝ, 0 < ε → A.Ready (p-ε) b) : A.Ready p b := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h _ (half_pos he) _ (half_pos he)
  rw [show r - (p - ε/2) + ε/2 = r-p+ε by ring] at g
  exact ⟨B, r, hr, g⟩

lemma of_done (h : A.Gives B 0 0) (g : B.Done p) : A.Ready p 0 :=
  fun _ he => ⟨B, p, g, .of_forall fun n => (h.pow0 n).mono (by rw [sub_self]; positivity)
    (by simp)⟩

lemma step {r : ℝ} (hc : C.Done r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (A.pow n).Gives ((B.pow n).mul (C.pow n)) ((q-p + r+ε) * n) (b * n))
    (g : B.Ready q c) : A.Ready p (b + c) := by
  intro ε he
  obtain ⟨D, d, hd, gd⟩ := g _ (half_pos he)
  refine ⟨_, _, hd.mul hc, ?_⟩
  filter_upwards [h _ (half_pos he), gd] with n s f
  exact ((s.trans (f.carry _)).post (Gives.fold_mul D C n)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

end Ready

lemma log_le {v : Profile} (hv : v.Good) {r x y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : A.Gives B (r * n) b) (hx : A.price v = 2 ^ (x * n)) (hy : B.price v = 2 ^ (y * n)) :
    y ≤ x + r := by
  have ht := h.price_le hv
  rwa [hy, hx, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), ← add_mul,
    mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<n)] at ht

lemma price_pow_eq {v : Profile} (hp : A.price v = 2 ^ p) (n : ℕ) :
    (A.pow n).price v = 2 ^ (p * n) := by
  rw [price_pow, hp, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]

lemma Ready.lower (h : A.Ready p b) {v : Profile} (hv : v.Tight) (hq : A.price v = 2 ^ q) :
    p ≤ q := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨B, r, hr, g⟩ := h ε he
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and g).exists
  have hb := log_le hv.good hn f (price_pow_eq hq n) (price_pow_eq (hr.2 _ hv) n)
  linarith only [hb]

end Reso

open Reso
namespace Cap

lemma edge_done (a b : Plane) (I : Type) [Fintype I] [Nonempty I] :
    (edge a b I).Done (dist a b * bits I) :=
  ⟨.wire .., fun v hv => by rw [← hv]; exact v.wire_eq ..⟩

variable {s t : Finset Plane} {a b c : Plane} (I : Type) [Fintype I] [Nonempty I]

lemma label_fold (s : Finset Plane) (n : ℕ) :
    let A := label s (Fin n → I)
    let B := (label s I).pow n
    A.Gives B 0 0 ∧ B.Gives A 0 0 := by
  refine Gives.equiv (Equiv.piComm _)
    (fun _ _ _ h i j t => congrFun (h j t) i) ?_
  intro x
  simp [label, pow, Reso.pi, shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl

lemma edge_fold (a b : Plane) (n : ℕ) :
    (edge a b (Fin n → I)).Gives ((edge a b I).pow n) 0 0 := by
  refine (Gives.equiv (B := edge a b (Fin n → I)) (A := (edge a b I).pow n)
    (Equiv.arrowProdEquivProdArrow ..)
    (fun _ _ _ h => ⟨fun e => funext fun i => (h i).1 e, fun e => funext fun i => (h i).2 e⟩) ?_).2
  simp [edge, pow, Reso.pi, wire, Finset.prod_boole, funext_iff]
  exact fun _ => if_congr Iff.rfl rfl rfl

variable {I}


/-- Relay by attaching output indices as extra branches and
filtering by a Boolean predicate, itself priced. -/
lemma graft {A B : Reso} {p : ℝ} (d : B.X → A.X) (hd : B.L.Local A.L d)
    (g : B.X → I) (hin : ∀ y z, d y = d z → g y = g z → y = z) (m : B.X → Prop)
    (hm : TP B.L (fun y => if m y then 1 else 0) p)
    (h : ∀ y, A.T (d y) * (if m y then 1 else 0) = B.T y) : A.Gives B p (bits I) := by
  refine ⟨⟨fun z => (if d z.2 = z.1 then 1 else 0) * if m z.2 then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
  · intro z; split <;> split <;> simp
  · rw [← zero_add p]
    exact (Layout.pure_eq (hd.comp (A.L.local_snd B.L)) (A.L.local_fst B.L)).tp.mul
      (hm.pull (A.L.local_snd B.L))
  · intro x
    simp only [apply_ite norm, norm_one, norm_zero, ite_mul, one_mul, zero_mul,
      rpow_bits]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_le, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _)
      (fun y hy z hz => hin y z (((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).trans
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2).symm))
  · intro y
    simpa using h y

lemma insert_gives (ha : a ∈ s) (hb : b ∈ s) {p : ℝ}
    (m : Mask a b c I p) :
    (label s I).Gives ((label (insert c s) I).mul (edge a b I)) p (3 * bits I) := by
  let t := insert c s
  let j (x : s) : t := ⟨_, Finset.mem_insert_of_mem x.property⟩
  let ia : s := ⟨a, ha⟩
  let ib : s := ⟨b, hb⟩
  let ic : t := ⟨c, Finset.mem_insert_self ..⟩
  have sites (w : t) : w = ic ∨ ∃ x, w = j x :=
    (Finset.mem_insert.mp w.property).imp Subtype.ext (fun h => ⟨⟨_, h⟩, rfl⟩)
  rw [show 3 * bits I = bits (I × I × I) by rw [bits_prod, bits_prod]; ring]
  refine graft (fun z i => z.1 (j i)) (fun _ _ _ h i => h.1 (j i))
    (fun z => (z.1 ic, z.2)) ?_
    (fun z => m.test (z.1 (j ia)) z.2.1 (z.1 (j ib)) z.2.2 (z.1 ic))
    (m.tp (fun _ _ h => h.1 (j ia) rfl) (fun _ _ h => h.2.1 rfl)
      (fun _ _ h => h.1 (j ib) rfl) (fun _ _ h => h.2.2 rfl)
      (fun _ _ h => h.1 ic rfl)) ?_
  · intro y z hd hg
    refine Prod.ext (funext fun w => ?_) ((Prod.mk.inj hg).2)
    rcases sites w with rfl|⟨x, rfl⟩
    · exact (Prod.mk.inj hg).1
    · exact congrFun hd x
  rintro ⟨y, u, v⟩

  simp only [label, Reso.mul, edge, shared, tmul_apply, wire, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hy, hm⟩
    rw [hy ib ia, m.diag] at hm
    have e (w) : y w = y (j ia) := by
      rcases sites w with rfl|⟨x, rfl⟩
      · exact hm.1
      · exact hy x ia
    exact ⟨fun x z => (e x).trans (e z).symm, hm.2⟩
  · rintro ⟨hy, h⟩
    refine ⟨fun _ _ => hy _ _, ?_⟩
    rw [hy (j ib) (j ia), m.diag]
    exact ⟨hy _ _, h⟩

variable (I)

lemma Step.relay (h : Step s t a b c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((label s I).pow n).Gives (((label t I).pow n).mul ((edge a b I).pow n))
        ((perim3 a b c * bits I + ε) * n) (3 * bits I * n) := by
  filter_upwards [eventually_mask a b c I he] with n hm
  have drop : (label (insert c s) (Fin n → I)).Gives (label t (Fin n → I)) 0 0 :=
    Gives.push (Push.sh_drop h.sub h.ne)
  have post := ((label_fold I t n).1.pre drop).mul (edge_fold I a b n)
  rw [add_zero] at post
  have g := ((insert_gives h.left h.right hm.some).pre (label_fold I s n).2).post post
  exact g.mono le_rfl (by simp [bits_fun]; exact le_of_eq (by ring))

variable {k : ℕ}

lemma Chain.ready (h : Chain s t k) {δ r : ℝ}
    (g : (label t I).Ready (width t * bits I - δ) r) :
    (label s I).Ready (width s * bits I - δ) (3 * bits I * k + r) := by
  induction h with
  | refl =>
    have := bits_nonneg I
    exact g.mono le_rfl (le_add_of_nonneg_left (by positivity))
  | @cons s t u a b c n step _ ih =>
    rw [Nat.cast_add, Nat.cast_one, show 3 * bits I * (n + 1) + r =
      3 * bits I + (3 * bits I * n + r) by ring]
    refine Ready.step (edge_done a b I) ?_ (ih g)
    intro ε he
    rw [show (width t * bits I - δ) - (width s * bits I - δ) + dist a b * bits I =
      perim3 a b c * bits I by linear_combination bits I * step.exact_gain]
    exact step.relay I he

lemma ready (hs : s.Nonempty) :
    (label s I).Ready (width s * bits I) (10 * bits (s → I)) := by
  refine Ready.closed (fun δ hd => ?_)
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hw⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  have c1 : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c2 : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    simp [t]
    exact fun x hx => (hz x hx).le

  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have last : (label u I).Ready (width u * bits I - δ) 0 :=
    (Ready.of_done drop (edge_done ..)).mono (by
      change width u ≤ _ at hw
      linarith only [he, hm, mul_le_mul_of_nonneg_right hw hb]) le_rfl
  refine (c1.ready I (c2.ready I last)).mono le_rfl ?_
  have ht : (t.card : ℝ) ≤ s.card + 1 := by exact_mod_cast Finset.card_insert_le ..
  have hs1 : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  simp [bits_fun]
  linarith only [mul_le_mul_of_nonneg_right ht hb, mul_le_mul_of_nonneg_right hs1 hb, hb]

/-! ### Tight prices -/

variable {v : Profile}

lemma bool_price (v : Profile) (s : Finset Plane) :
    (label s Bool).price v = 2 ^ v.overhead s :=
  (v.rpow_log _ (Profile.shared_ne _ _)).symm

lemma Step.upper (h : Step s t a b c) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and (h.relay Bool he)).exists
  rw [bits_bool, mul_one] at f
  have e : (edge a b Bool).price v = 2 ^ dist a b := by
    rw [(edge_done a b Bool).2 v hv, bits_bool, mul_one]

  have hb := log_le hv.good hn f (y := v.overhead t + dist a b)
    (price_pow_eq (bool_price ..) _) (by
      rw [price_mul, price_pow_eq (bool_price ..), price_pow_eq e, add_mul,
        Real.rpow_add (by norm_num : (0:ℝ)<2)])
  linarith only [hb, h.exact_gain]

lemma Chain.upper (h : Chain s t k) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  induction h with
  | refl => exact le_rfl
  | cons step _ ih => exact ih.trans (step.upper hv)

end Cap

theorem Profile.Tight.overhead {v : Profile} (hv : v.Tight) (s : Finset Plane) :
    v.overhead s = width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    simp [width]
  have lo := (Cap.ready Bool hs).lower hv (Cap.bool_price v s)
  rw [bits_bool, mul_one] at lo
  refine le_antisymm ?_ lo
  clear lo
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s norm hs
    rw [← Finset.insert_erase hz]
    rcases (s.erase z).eq_empty_or_nonempty with he|hne
    · have eq : width {z} = 0 := by simpa using Cap.width_pair z z
      rw [he, v.overhead_subsingleton (by simp)]
      simp [eq]
    have hu := (Cap.chain hne (fun x hx => hm x (Finset.mem_of_mem_erase hx))).upper hv
    exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Envelope_Relay
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From wire tightness to shared-label tightness

Use the planar geometry relay construction of
`OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade` (also the source of some of the code).
These relays have controlled TP cost for their kernels. As the
kernel entries are integers, they are both defined over our subfield
and locally integral; hence for a price below cost we have
`p(kernel) ≤ H(kernel) ≤ TP bound`.

The relays imply (for wire-tight prices) that the slack of a shared
label cannot decrease along a cap chain. By the planar geometry, it
can then be bounded above by the slack of a wire plus arbitrarily
little, as in the cited file.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Flat.Cap

variable {K : Subfield ℂ} {H : ColdPrice K} {v : AbsoluteValue K ℝ} {p : FlexPrice Plane v}

/-- A complex tensor is defined over K with given price (in bits). -/
def Priced (p : FlexPrice Plane v) (A : Reso) (x : ℝ) : Prop :=
  ∃ T : A.X → K, (∀ i, K.subtype (T i) = A.T i) ∧ p.val A.L T = ↑(x * Real.log 2)

variable {A B : Reso} {x y : ℝ}

lemma Priced.mul (h : Priced p A x) (g : Priced p B y) :
    Priced p (A.mul B) (x + y) := by
  obtain ⟨T, ht, hx⟩ := h
  obtain ⟨U, hu, hy⟩ := g
  unfold Reso.mul
  refine ⟨tmul T U, fun i => ?_, ?_⟩
  · simp only [tmul_apply, map_mul, ht, hu]
  · dsimp only
    rw [p.val_tmul, hx, hy, add_mul, WithBot.coe_add]

lemma Priced.pow (h : Priced p A x) (n : ℕ) : Priced p (A.pow n) (x * n) := by
  obtain ⟨T, ht, hx⟩ := h
  refine ⟨tpow T n, fun i => ?_, ?_⟩
  · change (Fin n → A.X) at i
    change K.subtype (tpow T n i) = tpow A.T n i
    simp only [tpow_apply, map_prod, ht]
  · change p.val (A.L.pow n) _ = _
    rw [p.val_tpow, hx, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_comm x (n : ℝ), mul_assoc]

lemma relay_le (htp : H.tpUpper) (hp : BelowCost H p)
    (ha : Priced p A x) (hb : Priced p B y)
    {r b : ℝ} (h : A.Gives B r b) : y ≤ x + r := by
  obtain ⟨T, ht, hx⟩ := ha
  obtain ⟨U, hu, hy⟩ := hb
  obtain ⟨R⟩ := h
  choose f hf using fun i => (show ∃ n : ℤ, (n : ℂ) = R.k i from R.int i)
  let k := fun i => (f i : K)
  have hk (i) : K.subtype (k i) = R.k i := (map_intCast _ _).trans (hf i)
  have hk_le : p.val (A.L.prod B.L) k ≤ ↑(r * Real.log 2) := by
    have hi (i) : v (k i) ≤ 1 := p.ultra.apply_intCast_le_one
    refine (upper hp _ hi).trans (htp ?_)
    rw [show K.subtype ∘ k = R.k from funext hk]
    exact R.budget
  rw [← mul_le_mul_iff_left₀ log_two, add_mul, ← WithBot.coe_le_coe,
    WithBot.coe_add, ← hx, ← hy]
  refine le_trans ?_ (add_le_add le_rfl hk_le)
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract A.L (fun z => (z.2, z.2, z.1)) (fun _ => 1)
    (fun _ _ _ e => ⟨e.2, e.2, e.1⟩) (Layout.pure_const ..) (by simp) (fun y => ?_)
  apply K.subtype.injective
  simp only [mul_one, tmul_apply, map_sum, map_mul, ht, hk, hu, R.send]

variable (I : Type) [Fintype I] [Nonempty I] {s t : Finset Plane}

def price (p : FlexPrice Plane v) (s : Finset Plane) : ℝ :=
  p.real (sh s I) (shared s I K) / Real.log 2

lemma price_val (p : FlexPrice Plane v) (s : Finset Plane) :
    p.val (sh s I) (shared s I K) = ↑(price I p s * Real.log 2) := by
  rw [price, div_mul_cancel₀ _ log_two.ne']
  apply p.val_eq_real _ (Function.ne_iff.mpr ⟨(fun _ => Classical.arbitrary I), ?_⟩)
  simp [shared]

lemma label_priced (p : FlexPrice Plane v) (s : Finset Plane) :
    Priced p (label s I) (price I p s) :=
  ⟨_, fun i => by simp [label, shared, apply_ite K.subtype], price_val I p s⟩

lemma edge_priced (hw : WireTight H p) (a b : Plane) :
    Priced p (edge a b I) (dist a b * bits I) := by
  refine ⟨wire I K, fun i => ?_, ?_⟩
  · simp [edge, wire, apply_ite K.subtype]
  · unfold edge
    dsimp only
    rw [hw, val_wire, mul_assoc, bits_mul, Nat.card_eq_fintype_card]

def slack (p : FlexPrice Plane v) (s : Finset Plane) :=
  width s * bits I - price I p s

variable (htp : H.tpUpper) (hp : BelowCost H p) (hw : WireTight H p)
include htp hp hw

-- Along a step, the cap relay cost (up to ε per copy) is
-- the nominal increase in label price plus the wire price.
-- Since the output wire price is attained, the actual
-- increase in label price can then be bounded by the nominal one.
lemma slack_chain {k : ℕ} (h : Chain s t k) :
    slack I p s ≤ slack I p t := by
  induction h with
  | refl => exact le_rfl
  | @cons s t _ a b _ _ step _ ih =>
    apply le_trans _ ih
    refine le_of_forall_pos_le_add (fun ε he => ?_)
    obtain ⟨n, hn, relay⟩ := ((Filter.eventually_gt_atTop 0).and (step.relay I he)).exists
    have hb := relay_le htp hp ((label_priced I p s).pow n)
      (((label_priced I p t).pow n).mul ((edge_priced I hw a b).pow n)) relay
    rw [← add_mul, ← add_mul, mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn)] at hb
    unfold slack
    linear_combination hb - bits I * step.exact_gain

/-- Wire tightness and cost domination give the shared-label lower bound. -/
theorem le_shared (hs : s.Nonempty) :
    ↑(width s * Real.log (Fintype.card I)) ≤
      p.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) := by
  change _ ≤ p.val (sh s I) _
  rw [price_val, ← bits_mul, ← mul_assoc, WithBot.coe_le_coe, mul_le_mul_iff_left₀ log_two]
  change width s * bits I ≤ price I p s
  -- Grow s to u including two sufficiently far opposite points.
  -- Dropping to a wire between those points shows slack at u is small.
  suffices slack I p s ≤ 0 from sub_nonpos.mp this
  refine le_of_forall_pos_le_add fun δ hd => ?_
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hu⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  change width u ≤ _ at hu
  have c₁ : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c₂ : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    intro x hx
    rw [norm_neg]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    exact (hz x hx).le
  refine (slack_chain I htp hp hw c₁).trans ((slack_chain I htp hp hw c₂).trans ?_)
  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Reso.Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have hl := relay_le htp hp (label_priced I p u) (edge_priced I hw (-z) z) drop
  unfold slack
  linarith only [mul_le_mul_of_nonneg_right hu hb, hl, he, hm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Envelope_Close
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Thermalization of the height bound

The height obstruction plus TP upper bound yield the desired
product formula at each field of interest (for the very same cold
price).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Subfield ℂ}

/-- Wire-tight admissible prices have the full direct sum law. -/
def upgrade {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : H.tpUpper)
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I htp p.property.1 hw hs) hL hb)

variable [NumberField K]

def Setting.samples (C : Setting K) (htp : C.H.tpUpper)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := upgrade htp (p v) (hw v)
  av_map := C.av_apply v
  upper L _ h := upper (p v).property.1 L h

/-- Product formula from height and TP upper bound. -/
theorem thermalize (H : ColdPrice K) (height : H.height) (htp : H.tpUpper) :
    H.ProductFormulaAt (RingHom.id K) := by
  intro X _ L T hT h s t ht
  let C : Setting K := ⟨H, height, s, t, ht⟩
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT h
  exact ⟨C.samples htp p hw, hp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Height_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic tools for the height obstruction

* `rescale`: make a tensor integral while respecting given constraints
  on the absolute value of the scaling factor at each infinite place,
  as long as we have room in the mean. Application of Minkowski.
* `glue`: given local approximations to a fixed tensor, produce a
  simultaneous approximation as a linear combination of those. CRT.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {K X : Type} [Field K] [NumberField K] [Finite X]

open scoped Classical in
lemma cutoff {r : FinPlace K → ℝ} (hr : ∀ᶠ v in cofinite, r v = 0)
    (w : FinPlace K) (z : X → K) :
    ∃ d : K, ∀ v x, v.abv (((if v = w then 1 else 0) - d) * z x) ≤ exp (r v) := by
  -- Radii of approximation small enough to absorb denominators of `z`.
  let M (v : FinPlace K) := max 1 (v.place.abvMax z)
  let R v := exp (r v) / M v
  have hM v : 0 < M v := zero_lt_one.trans_le (le_max_left ..)
  have hR v : 0 < R v := div_pos (exp_pos _) (hM v)
  have event : ∀ᶠ v in cofinite, 1 ≤ R v := by
    filter_upwards [hr, Place.eventually_iff_fin.mp
      (Place.eventually_abvMax_le_one (Set.finite_range z))] with v hv hv'
    simp [R, M, hv, hv']
  obtain ⟨d, hone, hoff⟩ := FinPlace.integral_cutoff (Set.finite_singleton w)
    (fun v _ => hR v) hR event
  refine ⟨d, fun v x => ?_⟩
  rw [map_mul]
  have hx : v.abv (z x) ≤ M v :=
    (v.place.le_abvMax (Set.finite_range z) x).trans (le_max_right ..)
  refine (mul_le_mul_of_nonneg_left hx (v.abv.nonneg _)).trans ((le_div_iff₀ (hM v)).mp ?_)
  by_cases hv : v = w
  · rw [ite_eq_left hv, ← neg_sub, map_neg_eq_map]
    exact (hone v hv).le
  · rw [ite_eq_right hv, zero_sub, map_neg_eq_map]
    exact hoff v hv

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Height_Amp
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying a two-term expansion

Suppose our tensor is `E + Z` where `E` is small and `Z` cheap.
Split its `n`th power according to the number of factors Z:
the low part remains small, the high part remains cheap.

Binary expansion with price and local size estimates: compare
`OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Expansion`.
We use natural logarithms, consider all finite places and split by a threshold.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Real

variable {K X : Type} [Field K] {n : ℕ}

variable {E Z : X → K} {a d : ℝ}

variable [Finite X]

/-- Crude bound to monitor growth at infinity. -/
lemma arch_high (n : ℕ) (θ : ℝ) (w : InfinitePlace K)
    (hE : archEu w E ≤ exp a) (hZ : archEu w Z ≤ exp a) :
    archEu w (high E Z n θ) ≤ exp (n * (a + log 2)) :=
  arch_part (d := 0) _ _ hE (by simpa) (by simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Height_Obstruction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From archimedean to finite-place obstruction

Suppose we have a purely archimedean obstruction to exponential
savings (`ArchOnly`). We upgrade to `ColdPrice.height`: finite
places, with cheap perturbations, enter the height inequality.

Idea. If height is violated at a high power, we can patch perturbations
for the different finite places by scalar linear combinations.
We now have an integral tensor T, and a cheaper Z, so that T-Z
at finite places and T at infinity fit some rates with negative
mean. We want to:

* Rescale T-Z to be integral, with (rescaled) T archimedean-small;
* Amplify the expansion T-Z at infinity to violate `ArchOnly`.

But: Z can have uncontrolled size at infinity. So *first* we
amplify at finite places, using T = (T-Z) + Z. This trades a small
change in rates for a situation with control (at worst exponential
size at infinity, with price gap growing linearly).

* `Pair.amplify`: the first (finite-place) amplification.
* `Pair.endgame`: the second (archimedean) amplification.
* `Pair.obstruction`: putting these together.
* `archOnly_height`: applying this to prove the height obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real NumberField Filter Topology
open OAI.NumberTheory.Transcendence Tensor Arith Gauge

variable {K X : Type} [Field K] [Finite X]
  {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
  {T Z : X → K} {r : Place K → ℝ} {h g θ μ : ℝ}

lemma val_smul_eq (H : ColdPrice K) (L : Layout Plane X)
    {c : K} (hc : c ≠ 0) (T) : H.val L (c • T) = H.val L T := by
  rw [H.val_smul, trivAV_eq_one hc, logBot_one, zero_add]

lemma val_smul_le (H : ColdPrice K) (L : Layout Plane X)
    (c : K) (T) : H.val L (c • T) ≤ H.val L T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (val_smul_eq _ _ hc _).le

lemma val_tpow_eq (n : ℕ) (hp : H.val L T = ↑h) :
    H.val (L.pow n) (tpow T n) = ↑(n * h) := by
  rw [H.val_tpow, hp, ← WithBot.coe_nsmul, nsmul_eq_mul]

lemma arch_tpow_le (n : ℕ) {w : InfinitePlace K} {a : ℝ} (ha : archEu w T ≤ exp a) :
    archEu w (tpow T n) ≤ exp (n * a) := by
  rw [archEu_tpow, exp_nat_mul]
  exact pow_le_pow_left₀ (archEu_nonneg ..) ha _

/-- Subtracting a tensor with price cheaper by more than
the binary toll changes price by at most that toll. -/
lemma stability (hs : S.Nonempty) (hL : L.supp ⊆ S) (hb : 0 ≤ toll S)
    (hp : H.val L T = ↑h) (hz : H.val L Z ≤ ↑(h - g)) (hg : toll S < g) :
    ↑(h - toll S) ≤ H.val L (T - Z) ∧ H.val L (T - Z) ≤ ↑(h + toll S) := by
  constructor
  · have hbound : ↑(h - toll S) ≤ max (H.val L (T - Z)) (H.val L Z) := by
      have h' := H.val_add_le hs hL (T - Z) Z
      rw [sub_add_cancel, hp] at h'
      apply WithBot.le_of_add_le_add_right (z := ↑(toll S)) (by simp)
      rw [← WithBot.coe_add, sub_add_cancel]
      exact h'
    have hlt : H.val L Z < ↑(h - toll S) :=
      hz.trans_lt (WithBot.coe_lt_coe.mpr (by linarith only [hg]))
    exact (le_max_iff.mp hbound).resolve_right hlt.not_ge
  · rw [sub_eq_add_neg, ← neg_one_smul K Z, WithBot.coe_add]
    refine (H.val_add_le hs hL ..).trans (add_le_add (max_le hp.le ?_) le_rfl)
    exact (val_smul_le ..).trans (hz.trans (WithBot.coe_le_coe.mpr (by linarith only [hg, hb])))

variable [NumberField K]

/-- A tensor under consideration, with a cheap perturbation Z.
Finite-place bounds are estimated *with* the perturbation. -/
structure Pair (H : ColdPrice K) (L : Layout Plane X)
    (T Z : X → K) (r : Place K → ℝ) (h g : ℝ) : Prop where
  price : H.val L T = ↑h
  cheap : H.val L Z ≤ ↑(h - g)
  fin (v : FinPlace K) (x : X) : v.abv ((T - Z) x) ≤ exp (r (.fin v))
  arch (w : InfinitePlace K) : archEu w T ≤ exp (r (.inf w))

omit [Finite X] in
lemma arch_bound (r : Place K → ℝ) (E Z : X → K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w,
      max (archEu w E) (archEu w Z) ≤ exp (r (.inf w) + D) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun w =>
    max (archEu w E) (archEu w Z) - r (.inf w)).bddAbove
  refine ⟨max d 0, le_max_right .., fun w => le_trans ?_ (add_one_le_exp _)⟩
  linarith only [hd (Set.mem_range_self w), le_max_left d 0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ844VE.Transcendence_PeriodRelations_Score_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cold score extension of a plane price

Towards Schanuel, following MH §B7 “Scored tensors and the cold wire”.
Here we extend the Tensor.Flat.Profile API for scores.

Scores on a tensor format are just a function of the index. We
particularly want scores that are sums of per-leg contributions
(`IsScore`). For flexibility some definitions don't require `IsScore`.

Main prices:

* `rate`: exponential units, like Profile's `ρ`. Pairing be much less
  than one even on nonzero tensors (negative scores).
* `fee`: evaluated on **nonzero** tensors, the natural logarithm,
  i.e. MH's H⁎.

Scores are in nats. Beware `Profile.log` in bits.
`Profile.overhead` on a finite set of sites is the temperature/width
parameter, i.e. price in bits of one shared bit. So sharp (direct) sum
rules should use exponent inverse-overhead on exponential prices;
coarse sum incurs fee increment at most overhead × log (term count).

We formulate the sector supremum using all pure masks (and score lower
bounds on the mask's support) for simplicity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Scores -/

namespace IsScore

open Multiplicative
variable {L : Layout S X} {M : Layout S Y} {s : X → ℝ}

theorem factor (hs : IsScore L s) (A : Finset S) (hA : L.supp ⊆ A) :
    ∃ c : ℝ, ∃ f : S → X → ℝ, (∀ a, L.At a (f a)) ∧
      ∀ x, s x = c + ∑ a ∈ A, f a x := by
  obtain ⟨c, f, hf, he⟩ := Layout.Pure.factor hs A hA
  refine ⟨c.toAdd, fun a x => (f a x).toAdd, hf, fun x => ?_⟩
  simpa using congrArg toAdd (he x)

end IsScore

/-! ### Rates -/

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {v : Profile} {L : Layout Plane X} {T : X → ℂ} {s : X → ℝ} {r : ℝ}

lemma Hit.pi {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {U : ∀ i, A i → ℂ} {t : ∀ i, A i → ℝ} {b : I → ℝ}
    (h : ∀ i, Hit v (D i) (U i) (t i) (b i)) :
    Hit v (Layout.pi D) (tpi U) (fun x => ∑ i, t i (x i)) (∏ i, b i) := by
  choose M c hM hc he using h
  refine ⟨tpi M, ∑ i, c i, Layout.pure_tpi hM, fun x hx => ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi => hc i _ (Finset.prod_ne_zero_iff.mp hx i hi)
  · have hh : tpi U * tpi M = tpi (fun i => U i * M i) := by
      ext x; simp [Finset.prod_mul_distrib]
    rw [hh, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [he]

lemma Hit.pow (h : Hit v L T s r) (n : ℕ) :
    Hit v (L.pow n) (tpow T n) (total s n) (r ^ n) := by
  simpa using Hit.pi fun (_ : Fin n) => h

lemma Hit.bid (h : Hit v L T s r) : Bid v L T s r :=
  ⟨h.nonneg, 1, by simp, h.pow _⟩

lemma Hit.le (h : Hit v L T s r) : r ≤ rate v L T s := h.bid.le

lemma Bid.zero : Bid v L T s 0 :=
  Hit.bid ⟨0, 0, L.pure_const _, fun _ h => (h rfl).elim, by rw [mul_zero, v.zero, zero_mul]⟩

lemma rate_le (h : ∀ a, Bid v L T s a → a ≤ r) : rate v L T s ≤ r :=
  csSup_le ⟨_, Bid.zero⟩ h

variable (v L T s)

lemma rate_nonneg : 0 ≤ rate v L T s := Bid.zero.le

lemma rate_le_of_bound {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    rate v L T s ≤ v.ρ L T * Real.exp b :=
  rate_le fun _ hr => hr.bound hb

lemma mask_le_rate {M : X → ℂ} {c} (hM : L.Pure M) (hc : ∀ x, M x ≠ 0 → c ≤ s x) :
    v.ρ L (T * M) * Real.exp c ≤ rate v L T s :=
  Hit.le ⟨M, c, hM, hc, rfl⟩

lemma le_rate {b} (hb : ∀ x, b ≤ s x) : v.ρ L T * Real.exp b ≤ rate v L T s := by
  simpa using mask_le_rate v L T s (M := 1) (L.pure_const _) (fun x _ => hb x)

lemma entry_le_rate (x) (hx : T x ≠ 0) : Real.exp (s x) ≤ rate v L T s := by
  let M : X → ℂ := fun y => if y = x then 1 else 0
  have hM : L.Pure M := Layout.pure_eq L.local_id (L.local_const L x)
  refine le_trans ?_ (mask_le_rate v L T s (c := s x) hM ?_)
  · refine le_mul_of_one_le_left (Real.exp_pos _).le (v.one_le L ?_)
    intro h
    exact hx (by simpa [M] using congrFun h x)
  · simp [M]

lemma rate_const (c : ℝ) : rate v L T (fun _ => c) = v.ρ L T * Real.exp c :=
  le_antisymm (rate_le_of_bound v L T _ (fun _ _ => le_rfl)) (le_rate v L T _ (fun _ => le_rfl))

lemma rate_plain : rate v L T 0 = v.ρ L T :=
  (rate_const v L T 0).trans (by simp)

@[simp] lemma rate_zero : rate v L 0 s = 0 := by
  apply le_antisymm _ (rate_nonneg ..)
  exact (rate_le_of_bound v L 0 s (b := 0) (by simp)).trans (by rw [v.zero, zero_mul])

variable {T}
lemma rate_pos (h : T ≠ 0) : 0 < rate v L T s := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun e => h (funext e))
  exact (Real.exp_pos _).trans_le (entry_le_rate v L T s x hx)

@[simp] lemma rate_eq_zero : rate v L T s = 0 ↔ T = 0 :=
  ⟨fun he => by_contra fun h => (rate_pos v L s h).ne' he, fun he => he ▸ rate_zero ..⟩

lemma exp_fee (h : T ≠ 0) : Real.exp (fee v L T s) = rate v L T s :=
  Real.exp_log (rate_pos v L s h)

variable {v L s} {M : Layout Plane Y} {U : Y → ℂ} {t : Y → ℝ}

lemma Hit.equiv (h : Hit v L T s r)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r := by
  obtain ⟨m,c,hm,hc,rfl⟩ := h
  refine ⟨_, c, hm.pull he, fun y hy => (ht y).symm ▸ hc _ hy, ?_⟩
  symm
  congr 1
  exact v.equiv e he (fun y => by simp [hU])

lemma Hit.equiv_iff
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r ↔ Hit v L T s r :=
  ⟨fun h => h.equiv e.symm he.symm (by simp [hU]) (by simp [ht]),
    fun h => h.equiv e he hU ht⟩

lemma hit_pow_mul (m n : ℕ) :
    Hit v (L.pow (m*n)) (tpow T (m*n)) (total s (m*n)) r ↔
    Hit v ((L.pow n).pow m) (tpow (tpow T n) m) (total (total s n) m) r := by
  refine Hit.equiv_iff ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans
    (Equiv.curry ..)) (fun _ _ _ h i j => h _) (fun x => ?_) (fun x => ?_)
  · simpa only [Fintype.prod_prod_type] using!
      (finProdFinEquiv.prod_comp (fun i => T (x i))).symm
  · simpa only [Fintype.sum_prod_type] using!
      (finProdFinEquiv.sum_comp (fun i => s (x i))).symm

lemma Hit.repeat {n : ℕ} (h : Hit v (L.pow n) (tpow T n) (total s n) (r ^ n))
    {m : ℕ} (hm : n ∣ m) :
    Hit v (L.pow m) (tpow T m) (total s m) (r ^ m) := by
  obtain ⟨k,rfl⟩ := hm
  rw [mul_comm n, hit_pow_mul, pow_mul']
  exact h.pow k

open Filter Topology

lemma rate_limit (v : Profile) (L : Layout Plane X) (T s) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (rate v L T s)) ∧ ∀ n, Bid v L T s (a n) := by
  obtain ⟨a, -, ht, ha⟩ := exists_seq_tendsto_sSup (S := {r | Bid v L T s r})
    ⟨_,Bid.zero⟩ ⟨_,fun _ => Bid.le⟩
  exact ⟨a,ht,ha⟩

section Product
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable {D : ∀ i, Layout Plane (A i)} {V : ∀ i, A i → ℂ} {u : ∀ i, A i → ℝ}

lemma hit_transpose (n : ℕ) :
    Hit v ((Layout.pi D).pow n) (tpow (tpi V) n) (total (fun x => ∑ i, u i (x i)) n) r ↔
    Hit v (Layout.pi fun i => (D i).pow n) (tpi fun i => tpow (V i) n)
      (fun x => ∑ i, total (u i) n (x i)) r :=
  Hit.equiv_iff (Equiv.piComm _) (fun _ _ _ h i j => h j i)
   (fun _ => Finset.prod_comm) (fun _ => Finset.sum_comm)

lemma Bid.pi {b : I → ℝ} (h : ∀ i, Bid v (D i) (V i) (u i) (b i)) :
    Bid v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) (∏ i, b i) := by
  choose n hn he using fun i => (h i).2
  refine ⟨Finset.prod_nonneg (fun i _ => (h i).1), ∏ i, n i,
    Finset.prod_pos (fun i _ => hn i), ?_⟩
  rw [hit_transpose, ← Finset.prod_pow]
  exact Hit.pi fun i => (he i).repeat (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

variable (v D V u)
lemma le_rate_pi :
    ∏ i, rate v (D i) (V i) (u i) ≤
    rate v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) := by
  choose a ht ha using fun i => rate_limit v (D i) (V i) (u i)
  exact le_of_tendsto (tendsto_finsetProd _ (fun i _ => ht i))
    (Eventually.of_forall fun n => (Bid.pi fun i => ha i n).le)

end Product

lemma rate_pow (v : Profile) (L : Layout Plane X) (T s) (n : ℕ) :
    rate v (L.pow n) (tpow T n) (total s n) = rate v L T s ^ n := by
  apply le_antisymm
  · rcases eq_or_ne n 0 with rfl | hn
    · apply le_trans (rate_le_of_bound v _ _ _ (b := 0) (by simp [total]))
      simp [v.pow]
    refine rate_le fun r ⟨hr,m,hm,he⟩ => ?_
    let a := r ^ (n : ℝ)⁻¹
    have ha : a ^ n = r := Real.rpow_inv_natCast_pow hr hn
    rw [← ha]
    refine pow_le_pow_left₀ (Real.rpow_nonneg hr _) (Bid.le ?_) _
    refine ⟨Real.rpow_nonneg hr _, m*n, mul_pos hm (Nat.pos_of_ne_zero hn), ?_⟩
    rw [hit_pow_mul, pow_mul', ha]; exact he
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using! le_rate_pi v (fun _ : Fin n => L) (fun _ => T) (fun _ => s)

section Sum
variable {I : Type} [Fintype I] {B : Finset Plane}

/-- Coarse sum estimate from word bounds. -/
lemma sum_words (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (h : ∀ n (f : Fin n → I),
      rate v (L.pow n) (Profile.word w f) (total s n) ≤ r ^ n) :
    rate v L (∑ i, w i) s ≤ r * 2 ^ (v.overhead B * bits I) := by
  cases isEmpty_or_nonempty I
  · rw [Finset.univ_eq_empty, Finset.sum_empty, rate_zero]; positivity
  refine rate_le fun a ⟨_,n,hn,M,c,hM,hc,he⟩ => ?_
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
  rw [he, Profile.pow_words, Finset.sum_mul, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num), mul_assoc]
  obtain ⟨f,hf⟩ := v.sum ((L.supp_pow n).trans hL) (fun f => Profile.word w f * M)
  apply le_trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
  rw [mul_right_comm, bits_fun, Nat.card_fin, mul_comm (n : ℝ)]
  gcongr
  exact (mask_le_rate _ _ _ _ hM hc).trans (h n f)

/-- Coarse upper estimate from a decomposition. No score additivity assumptions. -/
lemma rate_le_ticket (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (hw : ∑ i, w i = T)
    (h : ∀ i, ∃ c, (∀ x, w i x ≠ 0 → s x ≤ c) ∧ v.ρ L (w i) * Real.exp c ≤ r) :
    rate v L T s ≤ r * 2 ^ (v.overhead B * bits I) := by
  rw [← hw]
  choose c hc hp using h
  apply sum_words hL w hr
  intro n f
  refine le_trans (rate_le_of_bound _ _ _ _ (b := ∑ j, c (f j)) ?_) ?_
  · intro x hx
    exact Finset.sum_le_sum fun j hj => hc _ _ (Finset.prod_ne_zero_iff.mp hx j hj)
  · rw [Profile.word, Layout.pow, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun _ _ => mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
      (fun j _ => hp (f j))

end Sum
end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_PeriodRelations_Score_Sectors
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sector formula and price comparison

Universal sector decomposition, compatible with all additive scores.
A word has a local type at each site, hence an overall marginal type
`sect` in an index set `Sector` (polynomial size for fixed tensor format).
Each sector gives a pure mask, usable not only at the original
layout but with the sites arbitrarily repositioned.

For additive scores, `rate` is precisely given by MH §B7's sector formula
(version with basis multiplicities), in the sense of
`rate_le_iff_sector`. The lower bound is immediate from the definition;
the upper bound is done via decomposition. This formula allows us,
for instance, to transfer convexity properties from plain prices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-- Alphabet on which we count occurrences: site and local leg index. -/
structure Keys (L : Layout S X) where
  site : L.supp
  idx : L.Leg site.1

noncomputable instance instFintypeKeysOfFinite [Finite X] (L : Layout S X) : Fintype (Keys L) := by
  haveI : Finite L.supp := L.finite_supp
  haveI : Finite (Keys L) := Finite.of_surjective
    (fun k : Σ a : L.supp, L.Leg a.1 => (⟨k.1,k.2⟩ : Keys L)) (fun k => ⟨⟨k.1,k.2⟩, rfl⟩)
  exact Fintype.ofFinite _

/-- Sector index (including possibly empty sectors). -/
abbrev Sector (L : Layout S X) (n : ℕ) := Keys L → Fin (n+1)

variable {n : ℕ}

/-- Fine sector decomposition by local types. -/
def sect (L : Layout S X) (x : Fin n → X) : Sector L n :=
  fun k => wordType (fun i => L.coord k.1.1 (x i)) k.2

variable {L : Layout S X}

lemma sect_at (k : Keys L) :
    (L.pow n).At k.1.1 (fun x => sect L x k) := by
  intro x y h
  unfold sect
  beta_reduce
  rw [show (fun i => L.coord k.1.1 (x i)) =
      (fun i => L.coord k.1.1 (y i)) from funext fun i => L.at_coord _ _ _ (h i)]

lemma sect_local :
    (L.pow n).Local (Layout.shared (fun k : Keys L => k.1.1) (Fin (n+1))) (sect L) :=
  Layout.local_pi fun k => (sect_at k).local_atom

variable [Finite X]

lemma IsScore.total_eq {s} (hs : IsScore L s) {x y : Fin n → X}
    (h : sect L x = sect L y) : total s n x = total s n y := by
  obtain ⟨c, f, hf, he⟩ := hs.factor L.finite_supp.toFinset (by simp)
  unfold total
  simp only [he, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have happ : wordType (fun i => L.coord a (x i)) = wordType (fun i => L.coord a (y i)) :=
    funext fun σ => congrFun h ⟨⟨a,by simpa using ha⟩,σ⟩
  obtain ⟨e,hperm⟩ := perm_of_wordType_eq happ
  exact Fintype.sum_equiv e _ _ fun i => hf a _ _ ((L.coord_eq_iff ..).mp (hperm i).symm)

def mask (K : Type) [Zero K] [One K] (q : Sector L n) (x : Fin n → X) : K :=
  if sect L x = q then 1 else 0

theorem mask_pure (K : Type) [CommMonoidWithZero K] (q : Sector L n) :
    (L.pow n).Pure (mask K q) :=
  Layout.pure_eq sect_local ((L.pow n).local_const _ q)

/-- Representative of a sector (if nonempty). -/
def sample [Nonempty X] (q : Sector L n) : Fin n → X := Function.invFun (sect L) q

lemma total_mask [Nonempty X] {s} (hs : IsScore L s)
    {K : Type} [Zero K] [One K] {q : Sector L n} {x}
    (hx : mask K q x ≠ 0) : total s n x = total s n (sample q) := by
  have he : sect L x = q := by_contra fun h => hx (ite_eq_right h)
  exact hs.total_eq (he.trans (Function.invFun_eq ⟨x,he⟩).symm)

section
variable {K : Type} [CommSemiring K]

theorem sum_mask (U : (Fin n → X) → K) :
    ∑ q : Sector L n, U * mask K q = U := by
  ext x
  simp [mask]

/-- Sector of a power. -/
def piece (q : Sector L n) (T : X → K) := tpow T n * mask K q

theorem sum_piece (L : Layout S X) (T : X → K) (n : ℕ) :
    ∑ q : Sector L n, piece q T = tpow T n := sum_mask _

lemma total_piece [Nonempty X] {s} (hs : IsScore L s)
    {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) :
    total s n x = total s n (sample q) :=
  total_mask hs (right_ne_zero_of_mul hx)

end

/-! ### Sector formula -/

variable [Nonempty X]
variable {v : Profile} {T : X → ℂ} {s : X → ℝ} {b : ℝ}

lemma piece_le_map (v : Profile) (hs : IsScore L s) (f : S → Plane)
    (q : Sector L n) (T : X → ℂ) :
    v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v (L.map f) T s ^ n := by
  rw [← rate_pow]
  apply mask_le_rate
  · simpa only [Layout.pow, Layout.map_pi] using (mask_pure ℂ q).map f
  · exact fun _ hx => (total_mask hs hx).ge

/-- Asymptotic sector decomposition estimate, also useful with custom
decompositions. -/
lemma rate_le_of_tickets {A : Layout Plane X} (hb : 0 ≤ b) (I : Type) [Finite I]
    (h : ∀ n : ℕ, 0 < n → ∃ (J : Type) (_ : Fintype J) (w : J → (Fin n → X) → ℂ),
      bits J ≤ bits (I → Fin (n+1)) ∧ (∑ i, w i) = tpow T n ∧
      ∀ i, ∃ c, (∀ x, w i x ≠ 0 → total s n x ≤ c) ∧
        v.ρ (A.pow n) (w i) * Real.exp c ≤ b ^ n) :
    rate v A T s ≤ b := by
  let B := A.finite_supp.toFinset
  refine Profile.le_of_slow I hb (v.overhead_nn B) (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (v.overhead_nn B) (bits_nonneg _))
  rw [← rate_pow]
  obtain ⟨J, _, w, hJ, hw, he⟩ := h n hn
  have hB : (A.pow n).supp ⊆ B := (A.supp_pow n).trans (by simp [B])
  refine (rate_le_ticket hB w (pow_nonneg hb n) hw he).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hJ (v.overhead_nn B))) (pow_nonneg hb n)

lemma rate_le_of_sector {A : Layout Plane X} (hs : IsScore L s)
    (hb : 0 ≤ b)
    (h : ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n) :
    rate v A T s ≤ b :=
  rate_le_of_tickets hb (Keys L) fun n hn =>
    ⟨Sector L n, inferInstance, fun q => piece q T, le_rfl, sum_piece ..,
     fun q => ⟨_, fun _ hx => (total_piece hs hx).le, h n hn q⟩⟩

/-- Exact sector formula (fine sectors, abstract layout positioned
by `f`). -/
theorem rate_le_iff_sector_map (hs : IsScore L s) (hb : 0 ≤ b) (f : S → Plane) :
    rate v (L.map f) T s ≤ b ↔
    ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n :=
  ⟨fun h n _ q => (piece_le_map v hs f q T).trans
    (pow_le_pow_left₀ (rate_nonneg ..) h n), rate_le_of_sector hs hb⟩

variable {A : Layout Plane X}

theorem fee_le_iff_sector_map (hs : IsScore L s) (hT : T ≠ 0)
    (f : S → Plane) :
    fee v (L.map f) T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector L n, piece q T ≠ 0 →
      Real.log (v.ρ ((L.map f).pow n) (piece q T)) + total s n (sample q) ≤ n * b := by
  rw [← Real.exp_le_exp, exp_fee _ _ _ hT, rate_le_iff_sector_map hs (Real.exp_pos _).le]
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun q => ?_
  by_cases h : piece q T = 0
  · rw [h, v.zero, zero_mul]
    exact iff_of_true (by positivity) (by simp)
  · have hp : 0 < v.ρ ((L.map f).pow n) (piece q T) :=
      zero_lt_one.trans_le (v.one_le _ h)
    rw [imp_iff_right h, ← Real.exp_nat_mul, ← Real.log_le_log_iff (by positivity)
      (Real.exp_pos _), Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]

/-! ### Convex geometry -/

/-- Conic convexity of a profile (unscored). All layouts are abstract,
positioned by maps into the plane. Includes positive homogeneity:
decomposing `a • p` semi-trivially gives one direction, then writing
`p` in terms of `a • p` gives the reverse. -/
def Conic (v : Profile) : Prop :=
  ∀ {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (T : X → ℂ)
  (p q : S → Plane) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    v.log (L.map fun i => a • p i + b • q i) T ≤
      a * v.log (L.map p) T + b * v.log (L.map q) T

lemma fee_plain (v : Profile) (A : Layout Plane X) (T : X → ℂ) :
    fee v A T 0 = Real.log (v.ρ A T) := by rw [fee, rate_plain]

@[simp] lemma fee_zero (v : Profile) (A : Layout Plane X) (s) : fee v A 0 s = 0 := by
  rw [fee, rate_zero, Real.log_zero]

omit [Finite X] [Nonempty X] in
lemma logρ_eq (v : Profile) (A : Layout Plane X) (T) :
    Real.log (v.ρ A T) = v.log A T * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne').symm

/-- Joint convexity in positions and scores. -/
theorem Conic.fee_joint (hv : Conic v) (hs : IsScore L s) {t} (ht : IsScore L t)
    (T : X → ℂ) (p q : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fee v (L.map fun i => a • p i + b • q i) T (fun x => a * s x + b * t x) ≤
      a * fee v (L.map p) T s + b * fee v (L.map q) T t := by
  by_cases hz : T = 0
  · simp [hz]
  rw [fee_le_iff_sector_map ((hs.mul a).add (ht.mul b)) hz]
  intro n hn k hk
  have h1 := (fee_le_iff_sector_map (v := v) hs hz p).mp le_rfl n hn k hk
  have h2 := (fee_le_iff_sector_map (v := v) ht hz q).mp le_rfl n hn k hk
  have h3 := hv (L.pow n) (piece k T) p q ha hb
  simp only [Layout.pow, Layout.map_pi] at h3
  rw [logρ_eq] at h1 h2 ⊢
  unfold total at h1 h2 ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Layout.pow] at h1 h2 ⊢
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linear_combination a * h1 + b * h2 + Real.log 2 * h3

lemma logρ_const (v : Profile) (L : Layout S X) (z : Plane) (T : X → ℂ) :
    Real.log (v.ρ (L.map fun _ => z) T) = 0 := by
  by_cases h : T = 0
  · rw [h, v.zero, Real.log_zero]
  have ha : (L.map fun _ => z).At z T := fun _ _ e =>
    congrArg T (L.separate fun i => e i rfl)
  rw [le_antisymm (v.le_one ha.pure) (v.one_le _ h), Real.log_one]

lemma Conic.fee_smul_le (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) ≤
      a * fee v (L.map p) T s := by
  simpa using hv.fee_joint hs hs T p p ha (le_refl 0)

theorem Conic.fee_smul (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) =
      a * fee v (L.map p) T s := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using! (fee_plain v (L.map fun _ => 0) T).trans (logρ_const ..)
  refine le_antisymm (hv.fee_smul_le hs T p ha.le) ((le_inv_mul_iff₀ ha).mp ?_)
  simpa [ha.ne'] using hv.fee_smul_le (hs.mul a) T (fun i => a • p i) (inv_nonneg.mpr ha.le)

theorem Conic.log_smul (hv : Conic v)
    (L : Layout S X) (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    v.log (L.map fun i => a • p i) T = a * v.log (L.map p) T := by
  have h := hv.fee_smul (IsScore.zero L) T p ha
  rw [show (fun x : X => a * (0 : X → ℝ) x) = 0 by ext; simp,
    fee_plain, fee_plain] at h
  unfold Profile.log Real.logb
  rw [h, mul_div_assoc]

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Obstruction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor Tensor.Flat

/-- A tight conic profile with the height obstruction. -/
def HeightObstruction : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ v : Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧ ThermalPrice.Height K v

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorBlock
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling block rules with aggregates to local tests

At a given connected partition, we wish to assign a header to each block
uniquely determined by equations involving certain totals in the block. A
vertex's contribution may depend on block names and headers at itself and
neighbors.

We compile the system into local constraints on auxiliary vertex-level
labels. Replicate headers on blocks, and use sum certificates via the
leaders in the induced maps of the blocks.

Even absent blocks have equations in the semantics; this doesn't entail
cost as there the aggregates are zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function Finset

namespace Block

variable {M : ℕ} {V A : Type}

variable {G : Map V} {n p : V → Fin M}

variable {B : ℕ}
  {St : Type}
  (S : SumScheme M B)

abbrev Label (A St : Type) := A × (St → S.alphabet)

end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end


