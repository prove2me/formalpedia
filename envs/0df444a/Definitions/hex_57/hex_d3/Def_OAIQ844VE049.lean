-- Prove2me | Definitions.hex_57.hex_d3.Def_OAIQ844VE049
-- name    : OAIQ844VE049
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:58:41.376695+00:00
-- url     : https://prove2.me/theorems/57d349d3-d957-5130-ab27-7e506f74fcc0
-- title:
--   Definitions bundle OAIQ844VE049 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 346 declarations of OpenAI's Lean: 52 definitions, 6 inductive types or structures, 16 instances and 272 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ManySortedModel.map_list`, `OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Geometry`, `OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.family`, `OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.request`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.AtMost`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.BoundaryBound`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Cashable`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Finance`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.FiniteObstruction`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.GradedTensor`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HasSpanBound`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalExpansion`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceComparison`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SpanBound`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.UniformBound`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightTest`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.bank`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.within`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.issue`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.issues`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.reserve`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.ruler`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Alpha`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Alpha.generators`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Alpha.pre`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Complete`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Dominated`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Elastic`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.R`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.map` and 18 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_ManySortedModel_TupleTransfer`, `ExtendedRiemannHypothesis_Price_Basic`, `ExtendedRiemannHypothesis_Price_HeightProfile`, `ExtendedRiemannHypothesis_Price_Restrict`, `Transcendence_Schanuel_Cube_Amplification`, `Transcendence_Schanuel_Cube_Geodesic`, `Transcendence_Schanuel_TensorHeight_Boundary`, `Transcendence_Schanuel_TensorHeight_Comparison`, `Transcendence_Schanuel_TensorHeight_Defect`, `Transcendence_Schanuel_TensorHeight_Expansion`, `Transcendence_Schanuel_TensorHeight_Plane`, `Transcendence_Schanuel_TensorHeight_Powers`, `Transcendence_Schanuel_TensorHeight_Signs`, `Transcendence_Schanuel_TensorHeight_Span`, `Transcendence_Schanuel_TensorHeight_UniformBounds`, `Transcendence_Schanuel_TensorHeight_Weights`, `Transcendence_Schanuel_TensorPrice_Basic`, `Transcendence_Schanuel_TensorPrice_Composition`, `Transcendence_Schanuel_TensorPrice_Duality`, `Transcendence_Schanuel_TensorPrice_Labels`, `Transcendence_Schanuel_TensorPrice_Menu`, `Transcendence_Schanuel_TensorPrice_Tensor`, `Transcendence_Tensor_Layout_Restrictions`.
--
--   **Imports.** It imports the bundles `OAIQ844VE020`, `OAIQ844VE023` and `OAIQ844VE024` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE073`, `OAIQ844VE075`, `OAIQ844VE076` and `OAIQ844VE095`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Zorn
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_dd.hex_59.Def_OAIQ844VE020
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
def map_list : Event fun M : ManySortedModel C => ∀ (f : M.ty (A ⟶ₛ B)) (l : List (M.ty A)),
    M.lmap f (M.list l) = M.list (l.map f) := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358)
    (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792)
    (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) B (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C B (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A)))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))))))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) l))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358)
    (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792)
    (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) B (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C B (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A)))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))))) (@of_eq_true (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) (a_2 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_3 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) a_1 (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_2 a_3)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) (a_1 a_2) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) a_1 a_3)))
    (@Eq.trans Prop (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) (a_2 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_3 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) a_1 (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_2 a_3)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) (a_1 a_2) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) a_1 a_3))) (∀ (a : C), True) True (@forall_congr C (fun (a : C) ↦ ∀ (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) (a_2 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_3 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) a_1 (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_2 a_3)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) (a_1 a_2) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) a_1 a_3))) (fun (a : C) ↦ True) fun (c : C) ↦ @Eq.trans Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)
    (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) a (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a_1 a_2)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (a a_1) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) a a_2))) (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c), True) True (@forall_congr (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) ↦ ∀ (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) a (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a_1 a_2)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (a a_1) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) a a_2))) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) ↦ True) fun
    (f : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) ↦ @Eq.trans Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a a_1)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f a) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f a_1))) (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c), True) True (@forall_congr (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ ∀ (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a a_1)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f a) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f a_1))) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ True) fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ @Eq.trans Prop (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq
    (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f a))) (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), True) True (@forall_congr (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f a))) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ True) fun (arg : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @Eq.trans Prop (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x arg)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f x) (@List.map
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f arg))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f arg)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f arg))) True (@congrFun' (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) Prop (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x arg))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f arg))) (@congrArg (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) → Prop) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x arg)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f arg)) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c))) (@List.map_cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f x arg)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f arg))) (@eq_self (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f arg)))) (implies_true (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (implies_true (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) (implies_true (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c))) (implies_true C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) B (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C B
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom
    (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) l))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)))) (@of_eq_true (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B a), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) a_1 (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a))) (@Eq.trans Prop (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B a), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) a_1 (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a))) (∀ (a : C), True) True (@forall_congr C (fun (a : C) ↦ ∀ (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B a), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a) a_1 (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)))
    (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B a))) (fun (a : C) ↦ True) fun (c : C) ↦ @Eq.trans Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) a (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c))) (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c), True) True (@forall_congr (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) ↦ @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) a (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c))) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) ↦ True) fun (f : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) ↦ @Eq.trans Prop (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f
    (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c))) True (@congrFun' (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) Prop (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c))) (@congrArg (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) → Prop) (@List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c))) (@List.map_nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c) f)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c))) (@eq_self (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)))) (implies_true (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty C B c)))
    (implies_true C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) B
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C B (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)), @Eq
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) l)))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)))) M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) B (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C B (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C B x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))))) M) (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A B)) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @List.rec (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (fun (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) l))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A
    (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B))))) (@congrArg (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)) Prop (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)) (fun (_a : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B _a)) (@List.map_nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f)))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A
    (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_nil C M A))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M B)) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M B))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M B) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_nil C M B))) (ticket f)))) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (ih : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs))) ↦ @Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs))))) (@congrArg (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)) Prop (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)) (fun (_a : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B _a)) (@List.map_cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) x xs)))
    (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A
    (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A x xs))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs))) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M B (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f x) _a)) (@Eq.symm (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C B)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M A B f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M B (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M B) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M A B f) xs)) ih))) (ticket_1 f x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)))))) l)))

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

variable [CommSemiring K]

/-! ## Restriction calculus -/

theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

/-! ## Multiplexing restrictions -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary price operations

Basic reasoning with prices that does not need the direct sum law.
In particular, variable reindexing and n-ary tensor products.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Restrict
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field restriction of prices
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}

variable [Finite X]

lemma ColdPrice.restrict_val (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).val L T = P.val L (i ∘ T) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cold price from a height obstruction

Take as input `TensorHeight.HeightObstruction` from the OAI.NumberTheory.Transcendence library:
on number fields within `ℂ` containing `i`, it supplies a
`Flat.Profile` with a height obstruction for archimedean + dyadic
measurements. Convert it to our price conventions and extract
an archimedean-only obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable (v : Profile) {X I : Type} [Fintype I]

variable [Finite X]

lemma exp_scaleBot {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne']
  | coe x =>
    rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Tensor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

variable {r s t : Raw K S}

/-! ### Commutative monoid -/

namespace Raw

/-! ### Mapping sites -/

lemma map_map (f : S → S') (g : S' → S'') (r : Raw K S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L r.val) (Layout.map_comp ..).symm

lemma map_id (r : Raw K S) : r.map id = r :=
  congrArg (fun L => of L r.val) (Layout.map_id _)

end Raw

lemma Raw.exists_ne (h : r.obj ≠ 0) : ∃ i, r.val i ≠ 0 := by
  by_contra! g
  exact h (obj_zero.mpr (funext g))

lemma Raw.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) : r.Iso s :=
  (obj_eq.mp h).resolve_right fun hz => z (obj_zero.mpr hz.1)

instance instNontrivialObj : Nontrivial (Obj K S) :=
  ⟨1, 0, fun h => one_ne_zero (congrFun ((Raw.obj_zero (r := .one K S)).mp h) ())⟩

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj K S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

lemma Obj.map_id (x : Obj K S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

instance instNoZeroDivisorsObj : NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))

/-! ### Restriction -/

namespace Obj

variable {x y z a b : Obj K S}

lemma Res.zero (x : Obj K S) : x.Res 0 := by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl

lemma Res.mul (h : x.Res y) (g : a.Res b) : (x * a).Res (y * b) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)

lemma Res.ne (h : x.Res y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩ := h
  exact hy (Raw.obj_zero.mpr (funext fun i => by rw [e]; simp [Raw.zero,Raw.of]))

lemma Res.pure (hx : x ≠ 0) (h : r.lay.Pure r.val) : x.Res r.obj := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq : r.val = fun j => s.val i * ((s.val i)⁻¹ * r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := fun _ => i) s.val (fun k _ _ _ => s.lay.refl k i)
    ((r.lay.pure_const _).mul h)

lemma Res.one (hx : x ≠ 0) : x.Res 1 :=
  Res.pure (r := .one K S) hx (Layout.pure_const _ 1)

lemma Res.map (h : x.Res y) (f : S → S') : (Obj.map f x).Res (Obj.map f y) := by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f

lemma Res.pow (h : x.Res y) (n : ℕ) : (x^n).Res (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

/-! ### Supports -/

lemma supp_obj (hr : r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  rw [supp, ite_eq_right hr]
  obtain ⟨e,he,_⟩ := Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x, e.symm y, fun g => h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x, e y, fun g => h ?_⟩
    simpa using he.symm i g

lemma supp_obj_le (r : Raw K S) : r.obj.supp ⊆ r.lay.supp := by
  by_cases h : r.obj = 0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset

lemma finite_supp (x : Obj K S) : x.supp.Finite := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)

lemma supp_mul (hx : x ≠ 0) (hy : y ≠ 0) : (x*y).supp = x.supp ∪ y.supp := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx, supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩ := Raw.exists_ne hx
  obtain ⟨j,_⟩ := Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j), fun a => h a.1⟩
  · exact ⟨(i,u),(i,v), fun a => h a.2⟩

lemma supp_of_dvd (hy : y ≠ 0) (h : x ∣ y) : x.supp ⊆ y.supp := by
  obtain ⟨z,rfl⟩ := h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left

lemma supp_map (f : S → S') (x : Obj K S) : (map f x).supp = f '' x.supp := by
  by_cases h : x = 0
  · simp [h]
  · obtain ⟨r,rfl⟩ := x.exists_rep
    rw [supp_obj h, ← Raw.map_obj, supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _

lemma map_congr {f g : S → S'} (h : Set.EqOn f g x.supp) : map f x = map g x := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L => (Raw.of L r.val).obj) (r.lay.map_congr h)

end Obj

/-! ### Wires and labels -/

namespace Raw

variable (K)

variable (a b : S) [Finite X]

lemma map_edge (f : S → S') : (edge K a b X).map f = edge K (f a) (f b) X := by
  refine congrArg (fun L => of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

variable [Finite I]

lemma map_label (g : S → S') (f : I → S) :
    (label K f X).map g = label K (g ∘ f) X := by
  refine congrArg (fun L => of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]

end Raw

/-! ### Base change -/

variable {L : Type} [Field L]

lemma Obj.map_base (g : S → S') (f : K →+* L) (x : Obj K S) :
    map g (base f x) = base f (map g x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

open Filter Topology
open scoped Pointwise

/-- A dual ticketing of `t` by objects in `A`: choose at most
`2^b` terms, realized in the same layout, such that any short dual
vector annihilating them annihilates the target. -/
def Tests (A : Set (Obj K S)) (c b : ℝ)
    [Fintype X] (L : Layout S X) (t : X → K) : Prop :=
  ∃ W : Finset (X → K), (W.card : ℝ) ≤ 2 ^ b ∧
    (∀ w ∈ W, (Raw.of L w).obj ∈ A) ∧
    ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0

/-- Dual ticket. Test in any representative (equivalent, test
in some representative). -/
def DualBound (A : Set (Obj K S)) (c b : ℝ) (x : Obj K S) : Prop :=
  ∀ (X) [Fintype X] (L : Layout S X) (t : X → K),
    (Raw.of L t).obj = x → Tests A c b L t

/-- Alphabet of packets, tagged by length. -/
abbrev Alpha (K S : Type) [Field K] := Set (ℕ × Obj K S)

/-- Words of total length n using positive-length packets. -/
def Words (A : Alpha K S) (n : ℕ) : Set (Obj K S) :=
  {x | ∃ (I : Type) (_ : Fintype I) (l : I → ℕ) (w : I → Obj K S),
    (∀ i, 0 < l i) ∧ (∀ i, (l i, w i) ∈ A) ∧ ∑ i, l i = n ∧ ∏ i, w i = x}

/-- Primitive packets. -/
def Packets (U : Set (Obj K S)) : Alpha K S :=
  {p | ∃ y ∈ U ^ p.1, y.Res p.2}

/-- Purchase of singular `x` from a menu `U`. -/
def AsymptoticSpan (x : Obj K S) (U : Set (Obj K S)) : Prop :=
  ∀ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ A : Alpha K S, A.Finite ∧ A ⊆ Packets U ∧
      ∀ᶠ n in atTop, DualBound (Words A n) (c*n) (ε*n) (x^n)

/-- Asymptotic transaction. Includes closure under spectators,
restrictions and site maps as part of the test. -/
def AsymptoticOrder (U V : Set (Obj K S)) : Prop :=
  ∀ (T) [Finite T] [Nonempty T] (f : S → T) (m : ℕ) x,
    x ∈ (Obj.map f '' U)^m → ∀ s z : Obj K T, (s * x).Res z →
    AsymptoticSpan z ({s} * (Obj.map f '' V)^m)

/-- Live menu (can include zero harmlessly). -/
def Live (U : Set (Obj K S)) := ∃ x ∈ U, x ≠ 0

/-- Predicate for log price (in bits; by convention log price of zero
is assigned 0, as a dummy value). -/
structure IsPrice (p : Obj K S → ℝ) : Prop where
  zero : p 0 = 0
  nonneg (x) : 0 ≤ p x
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  res {x y} : x.Res y → p y ≤ p x
  tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y

/-- Log prices, as subtype. -/
def Price (K S : Type) [Field K] := {p : Obj K S → ℝ // IsPrice p}

instance instCoeFunPriceForallObjReal : CoeFun (Price K S) fun _ => Obj K S → ℝ := ⟨Subtype.val⟩
instance instTopologicalSpacePrice : TopologicalSpace (Price K S) := by unfold Price; infer_instance

namespace Price

variable (p : Price K S)

@[ext]
lemma ext {p q : Price K S} (h : ∀ x, p x = q x) : p = q := Subtype.ext (funext h)

lemma spec : IsPrice (p : Obj K S → ℝ) := p.2

@[simp] lemma zero : p 0 = 0 := p.spec.zero

lemma nonneg (x) : 0 ≤ p x := p.spec.nonneg x

lemma mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y := p.spec.mul

lemma res {x y} : x.Res y → p y ≤ p x := p.spec.res

lemma tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y := p.spec.tx

@[simp] lemma one : p 1 = 0 := by
  have := p.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rwa [one_mul, eq_comm, add_eq_left] at this

lemma mul_le (x y) : p (x*y) ≤ p x + p y := by
  by_cases hx : x = 0
  · simpa [hx] using p.nonneg y
  by_cases hy : y = 0
  · simpa [hy] using p.nonneg x
  exact (p.mul hx hy).le

@[simp] lemma pow (x) (n : ℕ) : p (x^n) = n * p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, p.mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]

lemma prod {J : Type*} (s : Finset J) (f : J → Obj K S) (h : ∀ i ∈ s, f i ≠ 0) :
    p (∏ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      p.mul h.1 (Finset.prod_ne_zero_iff.mpr h.2), ih h.2]

lemma prod_le {J : Type*} (s : Finset J) (f : J → Obj K S) :
    p (∏ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  by_cases h : ∏ i ∈ s, f i = 0
  · rw [h,p.zero]
    exact Finset.sum_nonneg fun _ _ => p.nonneg _
  exact (p.prod _ _ (Finset.prod_ne_zero_iff.mp h)).le

/-- Wire distance. -/
def d (a b : S) := p (Raw.edge K a b (Fin 2)).obj

/-- Width. -/
def width [Finite I] (g : I → S) := p (Raw.label K g (Fin 2)).obj

/-- Exponential units. -/
def ρ (x : Obj K S) : ℝ := if x = 0 then 0 else 2 ^ p x

@[simp] lemma ρ_zero : p.ρ 0 = 0 := by simp [ρ]

lemma ρ_of {x} (h : x ≠ 0) : p.ρ x = 2 ^ p x := ite_eq_right h

@[simp] lemma ρ_mul (x y) : p.ρ (x*y) = p.ρ x * p.ρ y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [p.ρ_of (mul_ne_zero hx hy), p.ρ_of hx, p.ρ_of hy, p.mul hx hy,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]

@[simp] lemma ρ_one : p.ρ 1 = 1 := by simp [ρ]

end Price

/-! ### Changing the sites and scale -/

lemma AsymptoticOrder.map {U V : Set (Obj K S)} (h : AsymptoticOrder U V) (f : S → S') :
    AsymptoticOrder (Obj.map f '' U) (Obj.map f '' V) := by
  intro T _ _ g m
  rw [Set.image_image, Set.image_image]
  have eq : _ := funext (Obj.map_map (K := K) f g)
  simp_rw [eq]
  exact h T _ m

lemma Live.map {U : Set (Obj K S)} (h : Live U) (f : S → S') : Live (Obj.map f '' U) :=
  let ⟨x,hx,z⟩ := h
  ⟨Obj.map f x, ⟨_,hx,rfl⟩, by simpa using z⟩

def Price.pull (p : Price K S') (f : S → S') : Price K S :=
  ⟨fun x => p (Obj.map f x), {
    zero := by simp
    nonneg := fun _ => p.nonneg _
    mul := by
      intro x y hx hy
      rw [map_mul]
      exact p.mul (by simpa using hx) (by simpa using hy)
    res := fun h => p.res (h.map _)
    tx := by
      intro x V hf hl h
      obtain ⟨_, ⟨y,hy,rfl⟩,g⟩ := p.tx (hf.image _) (hl.map f)
        (x := Obj.map f x) (by simpa using h.map f)
      exact ⟨_,hy,g⟩
  }⟩

@[simp] lemma Price.pull_apply (p : Price K S') (f : S → S') (x) :
    p.pull f x = p (Obj.map f x) := rfl

lemma Price.pull_comp (p : Price K S'') (f : S → S') (g : S' → S'') :
    p.pull (g ∘ f) = (p.pull g).pull f := by
  ext x
  simp [Obj.map_map]

namespace Price

variable (p : Price K S)

@[simp] lemma d_pull (f : S' → S) (a b) : (p.pull f).d a b = p.d (f a) (f b) := by
  simp only [d,pull_apply]
  rw [← Raw.map_obj,Raw.map_edge]

@[simp] lemma width_pull [Finite I] (f : S' → S) (g : I → S') :
    (p.pull f).width g = p.width (f ∘ g) := by
  simp only [width,pull_apply]
  rw [← Raw.map_obj,Raw.map_label]

def scale (c : ℝ) (h : 0 ≤ c) : Price K S :=
  ⟨fun x => c * p x, {
    zero := by simp
    nonneg := fun _ => mul_nonneg h (p.nonneg _)
    mul := by intro x y hx hy; rw [p.mul hx hy, mul_add]
    res := fun g => mul_le_mul_of_nonneg_left (p.res g) h
    tx := by
      intro x V hf hl t
      obtain ⟨y,hy,g⟩ := p.tx hf hl t
      exact ⟨_,hy,mul_le_mul_of_nonneg_left g h⟩
  }⟩

@[simp] lemma scale_apply (c h x) : p.scale c h x = c * p x := rfl

@[simp] lemma d_scale (c h a b) : (p.scale c h).d a b = c * p.d a b := rfl

@[simp] lemma width_scale [Finite I] (c h) (g : I → S) :
    (p.scale c h).width g = c * p.width g := rfl

instance instZero : Zero (Price K S) := ⟨⟨fun _ => 0, {
  zero := rfl
  nonneg := fun _ => le_rfl
  mul := by intros; simp
  res := fun _ => le_rfl
  tx := by
    rintro x V _ ⟨y,h,_⟩ _
    exact ⟨y,h,le_rfl⟩
}⟩⟩

@[simp] lemma zero_apply (x) : (0 : Price K S) x = 0 := rfl

/-! ### Pointwise topology -/

lemma continuous_val : Continuous (fun p : Price K S => (p : Obj K S → ℝ)) :=
  continuous_subtype_val

lemma continuous_eval (x) : Continuous (fun p : Price K S => p x) :=
  (continuous_apply x).comp continuous_val

lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Price K S}
    (h : ∀ x, Continuous (fun a => f a x)) : Continuous f :=
  IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi h)

lemma continuous_pull (f : S → S') : Continuous (fun p : Price K S' => p.pull f) :=
  continuous_of (fun _ => continuous_eval _)

lemma continuous_d (a b : S) : Continuous (fun p : Price K S => p.d a b) :=
  continuous_eval _

instance instT2Space : T2Space (Price K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPrice p})

lemma closed : IsClosed {p : Obj K S → ℝ | IsPrice p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  let D := {p : Obj K S → ℝ | IsPrice p}
  have aux (E : Set _) (hc : IsClosed E) (hs : D ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (continuous_apply _) continuous_const)
      (fun _ g => g.zero)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (continuous_apply _))
        (fun _ g => g.nonneg _)
    mul := fun {x y} hx hy =>
      aux {p | p (x*y) = p x + p y}
        (isClosed_eq (continuous_apply _) ((e x).add (e y)))
        (fun _ g => g.mul hx hy)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x}
        (isClosed_le (continuous_apply _) (continuous_apply _)) (fun _ g => g.res hxy)
    tx := fun {x V} hf hl t =>
      aux {p | ∃ y ∈ V, p x ≤ p y} (by
        have eq : {p : Obj K S → ℝ | ∃ y ∈ V, p x ≤ p y} =
            ⋃ y ∈ V, {p | p x ≤ p y} := by ext; simp
        rw [eq]
        exact hf.isClosed_biUnion fun y _ => isClosed_le (e x) (e y))
        (fun _ g => g.tx hf hl t)
  }

end Price

/-! ### Main interface -/

/--
Auxiliary law package for the Schanuel proof. Absolute,
including existence crucial to the argument (wire metric is the
Euclidean plane on some dual price).
-/
class Laws : Prop where

  /-- General purchase introduction. To prove a purchase:
  at each accuracy it suffices to ticket at sufficiently large
  multiples of some fixed block size. Even packets known to be
  purchasable suffice. -/
  splice {K S : Type} [Field K] (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V

  /-- Tropical separation implies transactions, including all spectators. -/
  compare {K S : Type} [Field K] [Finite S] [Nonempty S]
    (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V

  /-- Wire geometry, also on infinite site sets. -/
  wirelaws {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d

  /-- Add fresh sites; impose convexity constraints along a pair of
  retractions. This is simultaneous, with no loss in accuracy.
  In particular one can insert metric segments. -/
  stretch {K S T : Type} [Field K]
    [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)

  /-- Planar prices exist despite dual obstruction tests only asking about
  small functionals. -/
  plane (K : Type) [Field K] [NumberField K] : ∃ p : Price K Plane, p.d = dist

  compact {K S : Type} [Field K] (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}

  /-- Extend exactly on complex tensors. Fit to ordinary profile
  formalism (for Plane) below. -/
  lift {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    ∃ q : Price ℂ S, ∀ x, q (Obj.base σ x) = p x
  profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj

  /-- Sharp sum cost at the actual site set. -/
  summation {K S : Type} [Field K] (p : Price K S)
    {X I J : Type} [Finite X] [Finite I] [Fintype J] [Nonempty J]
    (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J

  wire {K S : Type} [Field K] (p : Price K S)
    (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b * bits X

  label {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S)
    (X : Type) [Finite X] [Nonempty X] :
    p (Raw.label K g X).obj = p.width g * bits X

  width_mono {K S : Type} [Field K] (p : Price K S)
    {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g

  d_width {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S) (i j : I) :
    p.d (g i) (g j) ≤ p.width g

  width_star {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i)

  /-- Format bound via width. -/
  cost {K S : Type} [Field K] (p : Price K S)
    (r : Raw K S) {I : Type} [Finite I] (g : I → S) (h : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X

  colocate {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (a : T) : p (Obj.map (fun _ => a) x) = 0

  move {K S T : Type} [Field K] (p : Price K T)
    (r : Raw K S) (s : Finset S) (hs : r.lay.supp ⊆ s) (f g : S → T) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X

/-! ### High-level API -/

variable [Laws]

lemma buy_of_prices [Finite S] [Nonempty S] (x : Obj K S)
    (V : Set (Obj K S)) (hV : V.Finite) (hl : Live V)
    (h : ∀ p : Price K S, ∃ y ∈ V, p x ≤ p y) :
    AsymptoticSpan x V := by
  have t := Laws.compare ({x,1} : Set (Obj K S)) V
    ((Set.finite_singleton _).insert _) ⟨1,by simp,one_ne_zero⟩ hV hl
    (by
      rintro p _ (rfl | rfl)
      · exact h p
      · obtain ⟨y,hy,_⟩ := hl
        exact ⟨y,hy,p.one.le.trans (p.nonneg y)⟩)
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  specialize t S id 1 x
  rw [e, Set.image_id, pow_one] at t
  specialize t (by simp) 1 x (by rw [one_mul])
  simpa using t

namespace Price

variable (p : Price K S)

omit [Laws] in
lemma d_nonneg (a b) : 0 ≤ p.d a b := p.nonneg _

omit [Laws] in
lemma width_nonneg [Finite I] (g : I → S) : 0 ≤ p.width g := p.nonneg _

lemma add_le [Finite X] (L : Layout S X) (t u : X → K)
    {I} [Finite I] (g : I → S) (h : L.supp ⊆ Set.range g) :
    p (Raw.of L (t + u)).obj ≤ max (p (Raw.of L t).obj) (p (Raw.of L u).obj) + p.width g := by
  obtain ⟨j,b⟩ := Laws.summation p L (fun b : Bool => if b then t else u) g h
  have e : bits Bool = 1 := by norm_num [bits]
  rw [e,mul_one] at b
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at b
  apply b.trans
  split
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

end Price

lemma obj_motion [Fintype S] (x : Obj K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p (Obj.map f x) ≤ p (Obj.map g x) + (∑ i, p.d (f i) (g i)) * C := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨bits r.X, bits_nonneg _, fun p => Laws.move _ r _ (by simp)⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_Cube_Geodesic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval

variable {K S T : Type} [Field K]

/-- A subset of the laws for a fixed field. -/
class Geometry (K : Type) [Field K] : Prop where
  wirelaws {S : Type} (p : Price K S) : WireLaws p.d
  compact {S : Type} (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  stretch {S T : Type} [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)

lemma geometry [Laws] (e : K →+* ℂ) : Geometry K where
  wirelaws := Laws.wirelaws e
  compact := Laws.compact
  stretch := Laws.stretch

lemma pull_id (p : Price K S) : p.pull id = p := by
  ext; rw [Price.pull_apply, Obj.map_id]

lemma dist_pull (p : Price K T) (f : S → T) :
    (p.pull f).d = Distance.pull p.d f :=
  funext fun a => funext fun b => Price.d_pull _ _ a b

lemma lift_obj {A : Type} [Nonempty A] (x : Obj K S) (e : A → S)
    (h : x.supp ⊆ range e) : ∃ y : Obj K A, Obj.map e y = x := by
  use Obj.map (Function.invFun e) x
  rw [Obj.map_map, Obj.map_congr (f := e ∘ Function.invFun e) (g := id)
      (fun _ hi => Function.invFun_eq (h hi)), Obj.map_id]

lemma finite_source [Nonempty S] (x : Obj K S) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (e : A → S) (y : Obj K A), Obj.map e y = x := by
  let a := Classical.arbitrary S
  let s := _root_.Insert.insert a x.supp
  have : Nonempty s := ⟨⟨a, mem_insert ..⟩⟩
  exact ⟨s, x.finite_supp.insert _, this, Subtype.val,
    lift_obj x _ (fun _ hi => ⟨⟨_, Or.inr hi⟩, rfl⟩)⟩

variable [Geometry K]

/-- The distance matrix depends properly on price, even on infinite site sets. -/
theorem proper [Nonempty S] : IsProperMap (Price.d : Price K S → Distance S) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi fun _ => continuous_pi fun _ => Price.continuous_d .., ?_⟩
  intro F d hd
  have lim (x : Obj K S) : ∃ r, Tendsto (fun p : Price K S => p x) F (𝓝 r) := by
    obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
    let P (p : Price K S) := p.pull e
    have bound : ∀ᶠ p in F, ∀ a b, (P p).d a b ≤ d (e a) (e b) + 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      unfold P; simp only [Price.d_pull]
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd (e a)) (e b) (ge_mem_nhds (lt_add_one _))
    obtain ⟨q, _, h⟩ := (Geometry.compact (K := K) fun a b => d (e a) (e b) + 1)
      |>.ultrafilter_le_nhds (F.map P) (le_principal_iff.mpr bound)
    exact ⟨_, ((Price.continuous_eval y).tendsto q).comp (show Tendsto P F (𝓝 q) from h)⟩
  choose p hp using lim
  exact ⟨⟨p, Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr hp) (Eventually.of_forall Price.spec)⟩,
    tendsto_id'.mp (IsInducing.subtypeVal.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hp))⟩

/-- Stretch, with incidence conclusion. -/
theorem stretch [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := Geometry.stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  have e : q.d (i (f z)) (i (g z)) = p.d (f z) (g z) := by rw [← Price.d_pull, eq]
  rw [hf, hg, (Geometry.wirelaws p).self] at a b
  have c := (Geometry.wirelaws q).triangle (i (f z)) z (i (g z))
  unfold Between
  rw [e] at c ⊢
  constructor <;> linarith only [a, b, c]

theorem addSite [Finite S] [Nonempty S] (p : Price K S) (a b : S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K (Option S), q.pull some = p ∧ Between q.d (some a) (some b) none t :=
  let ⟨q, e, _, h⟩ := stretch p some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  ⟨q, e, h none⟩

def family (K : Type) [Field K] [Geometry K] : Family where
  good {S} _ _ d := ∃ p : Price K S, p.d = d
  closed _ _ _ := proper.isClosed_range
  pull := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ f; exact ⟨_, dist_pull p f⟩
  smul := by
    rintro _ _ _ _ ⟨p, rfl⟩ s hs; exact ⟨p.scale s hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨p, rfl⟩ a b t ht
    obtain ⟨q, e, h⟩ := addSite p a b ht
    exact ⟨q.d, ⟨q, rfl⟩, by rw [← dist_pull, e], h⟩
  laws := by
    rintro _ _ _ _ ⟨p, rfl⟩; exact Geometry.wirelaws p

lemma space_of_segments [MetricSpace S] (p : Price K S) (e : p.d = dist)
    (h : ∀ (a b : S) (t : I), ∃ c, Between dist a b c t) : CAT.Space S where
  segment a b t := by
    obtain ⟨c, hc⟩ := h a b t
    refine ⟨c, fun z => ?_⟩
    let f : Fin 4 → S := ![a, b, c, z]
    have g : (family K).good (fun i j => dist (f i) (f j)) :=
      ⟨p.pull f, by rw [dist_pull, e]; rfl⟩
    rw [dist_comm z c, dist_comm z a, dist_comm z b,
      mul_comm (1 - (t : ℝ)) (t : ℝ)]
    exact (family K).cat (x := 0) (y := 1) (o := 2) g t.2 hc 3

/-! ### Compactness construction of geodesic hulls
Variation of the construction in WireGeometry.Realize, keeping prices.
-/

open Term

def request (K : Type) [Field K] : Term S → Set (Price K (Term S))
  | .leaf _ => univ
  | .join a b t => {q | Between q.d a b (join a b t) t}

omit [Geometry K] in
lemma closed_request (v : Term S) : IsClosed (request K v) := by
  cases v with
  | leaf => exact isClosed_univ
  | join a b t =>
    exact (isClosed_eq (Price.continuous_d ..)
        (continuous_const.mul (Price.continuous_d ..))).inter
      (isClosed_eq (Price.continuous_d ..) (continuous_const.mul (Price.continuous_d ..)))

lemma extension [Finite S] [Nonempty S] (p : Price K S) (a b : S) (t : I)
    {M : ℝ} (hd : ∀ x y, p.d x y ≤ M) :
    ∃ q : Price K (Option S), (∀ x y, q.d x y ≤ M) ∧
      q.pull some = p ∧ Between q.d (some a) (some b) none t := by
  let f (x : Option S) := x.getD a
  let g (x : Option S) := x.getD b
  obtain ⟨q, eq, h, h'⟩ := stretch p some f g (fun _ => rfl) (fun _ => rfl) t.2
  refine ⟨q, fun x y => ?_, eq, h' none⟩
  calc
    _ ≤ (1-(t:ℝ)) * (p.pull f).d x y + t * (p.pull g).d x y := h _
    _ ≤ (1-(t:ℝ)) * M + t * M := by
      rw [Price.d_pull, Price.d_pull]
      exact add_le_add (mul_le_mul_of_nonneg_left (hd ..) (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left (hd ..) t.2.1)
    _ = M := by ring

lemma finiteRequests [Finite S] [Nonempty S] (p : Price K S) {M : ℝ}
    (hd : ∀ x y, p.d x y ≤ M) (s : Finset (Term S)) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (q : Price K A) (f : Term S → A),
      (∀ x y, q.d x y ≤ M) ∧ q.pull (f ∘ leaf) = p ∧
      ∀ v ∈ s, q.pull f ∈ request K v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · let f : Term S → S
        | .leaf i => i
        | _ => Classical.arbitrary S
      exact ⟨S, inferInstance, inferInstance, p, f, hd, pull_id p, by simp⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image Term.height hne
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := ih _ (Finset.erase_ssubset hv)
    cases v with
    | leaf i =>
      refine ⟨A, inferInstance, inferInstance, q, f, hq, he, fun w hw => ?_⟩
      rcases eq_or_ne w (leaf i) with rfl|ne
      · trivial
      · exact req _ (Finset.mem_erase.mpr ⟨ne, hw⟩)
    | join a b t =>
      let v := join a b t
      obtain ⟨q', hq', e, bet⟩ := extension q (f a) (f b) t hq
      let g (u : Term S) := if u = v then none else some (f u)
      refine ⟨Option A, inferInstance, inferInstance, q', g, hq', ?_, ?_⟩
      · rw [show g ∘ leaf = some ∘ (f ∘ leaf) by ext; simp [g, v], Price.pull_comp, e, he]
      intro w hw
      cases w with
      | leaf => trivial
      | join x y z =>
        have lt : max x.height y.height + 1 ≤ v.height := hmax _ hw
        have hx : x ≠ v := ne_of_apply_ne Term.height (by omega)
        have hy : y ≠ v := ne_of_apply_ne Term.height (by omega)
        change Between (q'.pull g).d x y (join x y z) z
        simp only [Between, Price.d_pull, g, ite_eq_right hx, ite_eq_right hy]
        split
        · rename_i hh
          obtain ⟨rfl, rfl, rfl⟩ := Term.join.inj hh
          exact bet
        · rename_i hh
          have r : Between (q.pull f).d x y (join x y z) z :=
            req _ (Finset.mem_erase.mpr ⟨hh, hw⟩)
          simpa only [← e, Between, Price.d_pull] using r

lemma terms [Finite S] [Nonempty S] (p : Price K S) :
    ∃ q : Price K (Term S), q.pull leaf = p ∧ ∀ v, q ∈ request K v := by
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry p.d)).bddAbove
  have cmp := (Geometry.compact (fun _ _ => M)).inter_right
    (isClosed_eq (Price.continuous_pull (Geodesic.Term.leaf (S := S))) (continuous_const (y := p)))
  obtain ⟨r, ⟨-, hr⟩, h⟩ := cmp.inter_iInter_nonempty (request K) closed_request fun s => by
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := finiteRequests p
      (fun x y => hM (mem_range_self (x, y))) s
    rw [Price.pull_comp] at he
    exact ⟨_, ⟨fun x y => (q.d_pull f x y).le.trans (hq ..), he⟩, mem_iInter₂.mpr req⟩
  exact ⟨r, hr, mem_iInter.mp h⟩

variable [Laws]

omit [Geometry K] in
lemma pull_le (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0)
    (x : Obj K S) : p.pull f x ≤ p.pull g x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simpa [h] using Laws.move p r (r.lay.finite_supp.toFinset) (by simp) f g

lemma pull_eq (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g :=
  Price.ext fun x => (pull_le p f g h x).antisymm (pull_le _ _ _
    (fun i => ((Geometry.wirelaws p).comm ..).trans (h i)) _)

/-- Geodesic hull for a finite price. No completeness asserted. -/
theorem realize [Finite S] [Nonempty S] (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q, he, req⟩ := terms p
  let := (Geometry.wirelaws q).space
  let X := SeparationQuotient (Term S)
  let π : Term S → X := SeparationQuotient.mk
  choose g hg using (show Function.Surjective π from SeparationQuotient.surjective_mk)
  have iso (x y) : q.d x y = dist (π x) (π y) := rfl
  have e : (q.pull g).d = dist := by
    funext x y
    rw [Price.d_pull, iso, hg, hg]
  have sp : CAT.Space X := space_of_segments _ e fun x y t => by
    rw [← hg x, ← hg y]
    refine ⟨π (join (g x) (g y) t), req (join (g x) (g y) t)⟩
  refine ⟨X, inferInstance, sp, q.pull g, π ∘ leaf, e, ?_⟩
  rw [← Price.pull_comp, ← he]
  apply pull_eq
  intro i; rw [iso, Function.comp_apply, hg]; exact dist_self _

/-! ### Joint convexity of price -/

lemma joint_finite [Finite S] [Finite T] [Nonempty T]
    (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨q, rfl, h, h'⟩ := stretch p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have laws := Geometry.wirelaws q
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact le_antisymm
      ((laws.convex _ _ _ _ _ _ _ ht bet bet').trans (by simp [laws.self]))
      (q.d_nonneg ..)
  rw [← Price.pull_comp, eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map, Obj.map_map] at h
  exact h

theorem joint (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  rcases isEmpty_or_nonempty S with he|hne
  · rw [Subsingleton.elim a c, Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between, Price.d_pull]; exact hb (e i)) y
  simp only [Price.pull_apply, Obj.map_map] at h ⊢
  exact h

theorem chord [MetricSpace T] [CAT.Space T] (p : Price K T) (e : p.d = dist)
    (a b : S → T) (t : I) (x : Obj K S) :
    p.pull (fun i => CAT.chord (a i) (b i) t) x ≤
      (1-(t:ℝ))*p.pull a x + t*p.pull b x := by
  refine joint p a b _ t.2 (fun i => ?_) x
  rw [e]
  exact ⟨(dist_comm ..).trans (CAT.dist_chord_left ..), CAT.dist_chord_right ..⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_Cube_Amplification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice CAT Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical BigOperators

namespace Challenge

variable {K ι : Type} [Field K] [Fintype ι]

variable [Laws]
  [Geometry K]
  {A : ℝ}
  {r b : Batch}

variable [Nonempty ι]

omit [Laws] in
lemma tiles_real (r b : Batch) :
    (#(grid ι (N r b)):ℝ) = N r b * (J ι r b:ℝ) := by
  rw [← Fintype.card_coe]
  exact_mod_cast tiles (ι := ι) r b

omit [Laws] in
lemma core_real (r b : Batch) :
    (#(grid ι (Cube.core r b)):ℝ) =
      N r b * (J ι r b:ℝ) * (1-r.h)^Fintype.card ι := by
  rw [← tiles_real, card_grid, card_grid, Nat.cast_pow, Nat.cast_pow,
    ← mul_pow, ← core_div_N r b, mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')]

end Challenge

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Duality
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dual bounds for words of tensors
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

section DualBound

variable {A B : Set (Obj K S)} {c b c' b' : ℝ}
variable {x : Obj K S}

lemma DualBound.tests (h : DualBound A c b x) (r : Raw K S) [Fintype r.X]
    (he : r.obj = x) : Tests A c b r.lay r.val :=
  h _ _ _ he

lemma Tests.zero (A : Set (Obj K S)) (c b : ℝ) [Fintype X] (L : Layout S X) :
    Tests A c b L (0 : X → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) b,by simp,by simp⟩

lemma DualBound.zero (A : Set (Obj K S)) (c b : ℝ) : DualBound A c b 0 := by
  intro X _ L t e
  have : t = 0 := Raw.obj_zero.mp e
  rw [this]
  exact Tests.zero ..

lemma Tests.of_family {J : Type*} [Fintype X] {L : Layout S X} {t : X → K}
    (u : Finset J) (w : J → X → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (hw : ∀ i ∈ u, (Raw.of L (w i)).obj ∈ A)
    (h : ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ i ∈ u, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    Tests A c b L t := by
  refine ⟨u.image w,(Nat.cast_le.mpr Finset.card_image_le).trans hb,
    ?_,fun f ht g => h f ht fun _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact hw _ hi

lemma Tests.ticket [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) : DualBound A c b (Raw.of L t).obj := by
  intro Y fy M s he
  by_cases z : (Raw.of M s).obj = 0
  · exact DualBound.zero A c b _ M s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Y ≃ X at e
  change M.Local L e at hl
  change ∀ y, s y = t (e y) at hv
  obtain ⟨W,hb,hw,h⟩ := h
  refine Tests.of_family W (fun w y => w (e y)) hb ?_ ?_
  · intro w hwi
    have eq : (Raw.of M (fun y => w (e y))).obj = (Raw.of L w).obj :=
      Raw.obj_eq.mpr (.inl ⟨e,hl,fun _ => rfl⟩)
    rw [eq]
    exact hw _ hwi
  · intro f ht g
    simp_rw [hv]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine h _ (fun _ => ht _) ?_
    intro w hwi
    rw [← e.sum_comp]
    simpa using g _ hwi

lemma DualBound.refl (h : x ∈ A) (c : ℝ) : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],fun _ _ g => g _ (by simp)⟩

lemma DualBound.mono (h : DualBound A c b x)
    (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    DualBound B c' b' x := by
  intro X _ L t e
  obtain ⟨W,hw,hA,g⟩ := h _ _ _ e
  exact ⟨W,hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),
    fun _ hw => hab (hA _ hw), fun f ht => g f (fun x => (ht x).mono hc)⟩

lemma DualBound.prune (h : DualBound A c b x)
    (g : ∀ y ∈ A, y ≠ 0 → y.supp ⊆ x.supp → y ∈ B) :
    DualBound B c b x := by
  by_cases z : x = 0
  · exact z.symm ▸ DualBound.zero B c b
  intro X _ L t e
  obtain ⟨W,hw,hA,h⟩ := h _ _ _ e
  refine ⟨W.filter (· ≠ 0),
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hw,
    ?_,fun f ht r => h f ht ?_⟩
  · intro w hwi
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
    refine g _ (hA _ hm) (Raw.obj_ne.mpr hz) ?_
    subst x
    rw [Obj.supp_obj z]
    exact Obj.supp_obj_le _
  · intro w hm
    by_cases hz : w = 0
    · simp [hz]
    · exact r w (Finset.mem_filter.mpr ⟨hm,hz⟩)

lemma Tests.mono [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    Tests B c' b' L t :=
  (h.ticket.mono hab hc hb) _ _ _ rfl

lemma Tests.trans [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t)
    (g : ∀ w, (Raw.of L w).obj ∈ A → Tests B c b' L w) :
    Tests B c (b+b') L t := by
  obtain ⟨W,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun w : W => g w (hA w w.prop)
  refine ⟨Finset.univ.biUnion W',?_, ?_,fun f ht r => h f ht ?_⟩
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun w _ => hw' w)).trans ?_
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) b')
  · intro z hz
    obtain ⟨w,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hB w _ h
  · intro w hm
    exact hg ⟨w,hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩)

lemma DualBound.trans (h : DualBound A c b x)
    (g : ∀ y ∈ A, DualBound B c b' y) :
    DualBound B c (b+b') x := by
  intro X _ L t e
  exact (h _ _ _ e).trans fun _ hw => g _ hw _ _ _ rfl

lemma Tests.of_sum {I : Type*} [Fintype X] (L : Layout S X) (t : X → K)
    (u : Finset I) (w : I → X → K) (d : I → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (e : ∀ i, t i = ∑ j ∈ u, d j * w j i)
    (h : ∀ j ∈ u, (Raw.of L (w j)).obj ∈ A) :
    Tests A c b L t := by
  refine Tests.of_family u w hb h ?_
  intro f _ g
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (f _) (d j)]
  rw [← Finset.mul_sum,g _ hj,mul_zero]

end DualBound

/-! ### Alphabet combinatorics -/

section

variable {A B : Alpha K S} {x y : Obj K S} {m n : ℕ}

lemma word_single (h : (m,x) ∈ A) (hm : 0 < m) : x ∈ Words A m :=
  ⟨Unit, inferInstance, fun _ => m, fun _ => x, fun _ => hm, fun _ => h, by simp, by simp⟩

lemma word_mul (h : x ∈ Words A m) (g : y ∈ Words A n) :
    x*y ∈ Words A (m+n) := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  obtain ⟨J,_,l',w',hl',hw',rfl,rfl⟩ := g
  exact ⟨I ⊕ J,inferInstance,Sum.elim l l',Sum.elim w w',
    Sum.rec hl hl',Sum.rec hw hw',by simp,by simp⟩

lemma word_one : (1 : Obj K S) ∈ Words A 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩

lemma words_mul (A : Alpha K S) (m n : ℕ) :
    Words A m * Words A n ⊆ Words A (m+n) := by
  rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g

lemma words_mono (h : A ⊆ B) : Words A n ⊆ Words B n :=
  fun _ ⟨I,_,l,w,hl,hw,h1,h2⟩ =>
    ⟨I,inferInstance,l,w,hl,fun i => h (hw i),h1,h2⟩

@[elab_as_elim]
lemma word_induction {p : ℕ → Obj K S → Prop} (h : x ∈ Words A n)
    (one : p 0 1)
    (atom : ∀ m x, 0 < m → (m,x) ∈ A → p m x)
    (mul : ∀ m x n y, p m x → p n y → p (m+n) (x*y)) : p n x := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact mul _ _ _ _ (atom _ _ (hl i) (hw i)) ih

/-- The positive part as generators for the word monoid. -/
def Alpha.generators (A : Alpha K S) : Set (Multiplicative ℕ × Obj K S) :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})

lemma Alpha.generators_finite (h : A.Finite) : A.generators.Finite :=
  (h.inter_of_left _).image _

lemma words_iff :
    x ∈ Words A m ↔ (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators := by
  constructor
  · intro h
    refine word_induction h ?_ ?_ ?_
    · exact Submonoid.one_mem _
    · exact fun i x hi hx => Submonoid.subset_closure ⟨(i,x),⟨hx,hi⟩,rfl⟩
    · exact fun _ _ _ _ h g => Submonoid.mul_mem _ h g
  · intro h
    refine Submonoid.closure_induction (motive := fun i _ => i.2 ∈ Words A i.1.toAdd) ?_ ?_ ?_ h
    · rintro _ ⟨⟨i,x⟩,⟨hx,hi⟩,rfl⟩
      exact word_single hx hi
    · exact word_one
    · exact fun _ _ _ _ h g => word_mul h g

lemma words_zero (A : Alpha K S) : Words A 0 = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr word_one)
  rintro x ⟨I,_,l,w,hl,_,h,rfl⟩
  have : IsEmpty I :=
    ⟨fun i => (hl i).ne' (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)|>.mp h i (Finset.mem_univ _))⟩
  simp

lemma words_empty (hm : 0 < m) : Words (∅ : Alpha K S) m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨I,_,l,w,_,hw,rfl,rfl⟩
  have : IsEmpty I := ⟨hw⟩
  simp at hm

lemma word_union (h : x ∈ Words (A ∪ B) m) :
    ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j := by
  refine word_induction h ?_ ?_ ?_
  · exact ⟨_,_,zero_add _,_,word_one,_,word_one,one_mul _⟩
  · rintro n x hn (g|g)
    · exact ⟨_,_,add_zero _,_,word_single g hn,_,word_one,mul_one _⟩
    · exact ⟨_,_,zero_add _,_,word_one,_,word_single g hn,one_mul _⟩
  · rintro _ _ _ _ ⟨i,j,rfl,a,ha,b,hb,rfl⟩ ⟨k,l,rfl,c,hc,d,hd,rfl⟩
    exact ⟨i+k,j+l,add_add_add_comm ..,_,word_mul ha hc,_,word_mul hb hd,mul_mul_mul_comm ..⟩

lemma word_singleton (h : x ∈ Words {(n,y)} m) :
    ∃ k ≤ m, m = n*k ∧ x = y^k := by
  refine word_induction h ?_ ?_ ?_
  · exact ⟨0,le_rfl,(mul_zero _).symm,(pow_zero _).symm⟩
  · intro m x hm hx
    have e := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
    rw [e.1,e.2]
    exact ⟨1,e.1 ▸ hm,(mul_one _).symm,(pow_one _).symm⟩
  · rintro _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
    exact ⟨i+j, Nat.add_le_add hi hj,(mul_add ..).symm,(pow_add ..).symm⟩

lemma Packets.mono {U V : Set (Obj K S)} (h : U ⊆ V) : Packets U ⊆ Packets V :=
  fun _ ⟨x,hx,g⟩ => ⟨x, Set.pow_subset_pow_left h hx,g⟩

end

/-! ### Product of tickets -/

section

/-- Our weight bound. For the zero object any weight works. -/
def Raw.Light (r : Raw K S) (c : ℝ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ ∀ i, ShortEntry (c - bits r.X) (d * r.val i)

def Obj.Light (x : Obj K S) (c : ℝ) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧ r.Light c

variable {x y : Obj K S} {a b c : ℝ}

lemma Obj.light_obj {r : Raw K S} : r.obj.Light c ↔ r.Light c := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,d,hd,h⟩
  refine ⟨d,hd,fun i => ?_⟩
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  · rw [bits_congr f,hv]
    exact h _
  · rw [z,Pi.zero_apply,mul_zero]
    exact ShortEntry.zero _

lemma Obj.Light.mono (h : x.Light a) (hab : a ≤ b) : x.Light b :=
  let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,fun i => (g i).mono (by gcongr)⟩

lemma Obj.Light.one : (1 : Obj K S).Light 0 :=
  ⟨Raw.one K S,rfl,1,one_ne_zero,fun _ => by
    change ShortEntry (0 - bits Unit) (1 * (1 : K))
    rw [bits_subsingleton,sub_zero,one_mul]
    exact ShortEntry.one⟩

lemma Obj.Light.mul (h : x.Light a) (g : y.Light b) : (x*y).Light (a+b) := by
  obtain ⟨r,rfl,d,hd,u⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  refine ⟨r.prod s,rfl,d*e,mul_ne_zero hd he,?_⟩
  rintro ⟨i,j⟩
  have : Nonempty r.X := ⟨i⟩
  have : Nonempty s.X := ⟨j⟩
  change ShortEntry (a+b - bits (r.X × s.X)) ((d*e)*(r.val i * s.val j))
  rw [bits_prod, add_sub_add_comm, mul_mul_mul_comm]
  exact (u i).mul (v j)

lemma Obj.Light.pow (h : x.Light a) (n : ℕ) : (x^n).Light (a*n) := by
  induction n with
  | zero => simpa using (Obj.Light.one (K:=K) (S:=S))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

open NumberField in
lemma Obj.exists_light (x : Obj K S) : ∃ a : ℝ, 0 ≤ a ∧ x.Light a := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases k : NumberField K
  swap
  · exact ⟨0,le_rfl,r,rfl,1,one_ne_zero,fun _ h => (k h).elim⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) r.val
  let D := algebraMap (𝓞 K) K d.val
  have hd : D ≠ 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).not.mpr (nonZeroDivisors.ne_zero d.prop)
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun j : r.X × (K →+* ℂ) => ‖j.2 (D * r.val j.1)‖)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨n + bits r.X, add_nonneg (by positivity) (bits_nonneg _), r, rfl, D, hd, ?_⟩
  intro i
  rw [add_sub_cancel_right]
  refine fun _ => ⟨?_,fun σ => ?_⟩
  · obtain ⟨z,hz⟩ := h i
    rw [Algebra.smul_def] at hz
    exact hz ▸ z.prop
  · rw [Real.rpow_natCast]
    exact (hC (Set.mem_range_self (i,σ))).trans hn.le

lemma pierce [Fintype X] (t : X → K) (W : Finset (X → K))
    (h : ∀ f : X → K, (∀ x, ShortEntry (c+a) (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0)
    (r : Raw K S) [Fintype r.X] (hr : r.obj.Light a)
    (f : X → r.X → K) (hf : ∀ i j, ShortEntry c (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j, f i j * (w i * r.val j) = 0) :
    ∑ i, ∑ j, f i j * (t i * r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let F i := ∑ j, f i j * (d * r.val j)
  have eq (w : X → K) : ∑ i, F i * w i =
      d * ∑ i, ∑ j, f i j * (w i * r.val j) := by
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
  rw [← eq]
  refine h F (fun i => ?_) (fun w hm => by rw [eq,hw _ hm,mul_zero])
  exact (ShortEntry.sum _ (fun j => (hf i j).mul (g j))).mono (by linarith)

lemma DualBound.mul {A B : Set (Obj K S)} {p q : ℝ}
    (h : DualBound A (c+a) p x) (g : DualBound B (c+b) q y)
    (ha : y.Light a) (hb : ∀ z ∈ A, z.Light b) :
    DualBound (A*B) c (p+q) (x*y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := h.tests r rfl
  obtain ⟨V,hv,hn,G⟩ := g.tests s rfl
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ V) (fun w => tmul w.1 w.2) ?_ ?_ ?_)
  · rw [Finset.card_product,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
    exact Set.mul_mem_mul (hm _ hu) (hn _ hv)
  · intro f hf hw
    rw [Fintype.sum_prod_type]
    refine pierce _ _ H s ha (fun i j => f (i,j)) (fun _ _ => hf _) ?_
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [mul_comm (u _) (s.val _)]
    refine pierce _ _ G (Raw.of r.lay u) (hb _ (hm _ hu))
      (fun j i => f (i,j)) (fun _ _ => hf _) ?_
    intro v hv
    have eq := hw (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    rw [Fintype.sum_prod_type] at eq
    rw [Finset.sum_comm]
    simp_rw [mul_comm (v _) _]
    exact eq

lemma words_light {A : Alpha K S} (h : A.Finite) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ∀ x ∈ Words A n, x.Light (R*n) := by
  choose a _ ha using Obj.exists_light (K:=K) (S:=S)
  obtain ⟨C,hC⟩ := (h.image (fun p => a p.2)).bddAbove
  let R := max 0 C
  have hR : 0 ≤ R := le_max_left ..
  refine ⟨R,hR,fun n x g => ?_⟩
  refine word_induction g ?_ ?_ ?_
  · simpa using (Obj.Light.one (K:=K) (S:=S))
  · intro m x hm hx
    exact (ha x).mono (((hC ⟨(m,x),hx,rfl⟩).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hR (by exact_mod_cast hm)))
  · intro _ _ _ _ a b
    rw [Nat.cast_add,mul_add]
    exact a.mul b

end

/-! ### Exact-cost tickets -/

/-- DualBound at length m from a fixed finite subalphabet, passing at
every precision (for instance via an exact linear span). -/
def Single (A : Alpha K S) (m : ℕ) (x : Obj K S) (p : ℝ) : Prop :=
  ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ ∀ c, DualBound (Words D m) c p x

/-- Exact fallback. -/
def Complete (A : Alpha K S) : Prop :=
  ∀ m, 0 < m → ∀ x, ∃ p, 0 ≤ p ∧ Single A m x p

namespace Single

variable {A B : Alpha K S} {m n : ℕ} {x y : Obj K S} {p q : ℝ}

lemma mono (h : Single A m x p) (g : A ⊆ B) (l : p ≤ q) : Single B m x q :=
  let ⟨D,f,s,t⟩ := h
  ⟨D,f,s.trans g,fun c => (t c).mono (by rfl) le_rfl l⟩

lemma zero (A : Alpha K S) (m : ℕ) (p : ℝ) : Single A m 0 p :=
  ⟨∅,Set.finite_empty,Set.empty_subset _, fun _ => DualBound.zero _ _ _⟩

lemma atom (h : (m,x) ∈ A) (hm : 0 < m) : Single A m x 0 :=
  ⟨{(m,x)},Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    DualBound.refl (word_single rfl hm)⟩

lemma powers (h : Single A m x p) :
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ n c, DualBound (Words D (m*n)) c (p*n) (x^n) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨_,_,ha⟩ := x.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D,f,s,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Nat.cast_zero,mul_zero]
    exact DualBound.refl word_one
  | succ n ih =>
    intro c
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact ((ih _).mul (t _) ha (hb _)).mono (words_mul ..) le_rfl le_rfl

lemma of_finite {U : Set (Obj K S)}
    (hf : U.Finite) (h : ∀ c, DualBound U c p x)
    (g : ∀ z ∈ U, Single A m z q) :
    Single A m x (p+q) := by
  choose D f s t using fun i : U => g i i.prop
  let : Finite U := hf
  refine ⟨⋃ i, D i, Set.finite_iUnion f, Set.iUnion_subset s,fun c =>
    (h c).trans fun z hz =>
      (t ⟨z,hz⟩ c).mono (words_mono (Set.subset_iUnion _ _)) le_rfl le_rfl⟩

lemma of_sum [Finite X] (L : Layout S X) (t : X → K)
    [Fintype I] (w : I → X → K) (d : I → K)
    (e : ∀ i, t i = ∑ j, d j * w j i)
    (h : ∀ j, Single A m (Raw.of L (w j)).obj q) :
    Single A m (Raw.of L t).obj (bits I + q) := by
  let := Fintype.ofFinite X
  exact of_finite (Set.finite_range (fun j => (Raw.of L (w j)).obj)) (fun c =>
    Tests.ticket (Tests.of_sum L t Finset.univ w d (by simpa using card_le_rpow_bits I)
      e (fun j _ => Set.mem_range_self j))) (by rintro _ ⟨j,rfl⟩; exact h j)

end Single

lemma complete_of_basis {A : Alpha K S}
    (h : ∀ m, 0 < m → ∀ {X} [Finite X] (L : Layout S X) i,
      ∃ d : K, d ≠ 0 ∧ (m, (Raw.of L (fun j => if j = i then d else 0)).obj) ∈ A) :
    Complete A := by
  intro m hm x
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  choose d hd hmem using h m hm r.lay
  refine ⟨bits r.X + 0,add_nonneg (bits_nonneg _) le_rfl,
    Single.of_sum r.lay r.val _ (fun i => r.val i / d i) ?_
      (fun i => Single.atom (hmem i) hm)⟩
  intro i
  simp [hd]

lemma Live.complete {V : Set (Obj K S)} (h : Live V) :
    Complete (Packets V) := by
  obtain ⟨x,hx,z⟩ := h
  refine complete_of_basis ?_
  intro m _ X _ L i
  exact ⟨1,one_ne_zero,x^m,Set.pow_mem_pow hx,
    Obj.Res.pure (pow_ne_zero _ z)
      (Layout.pure_eq (M := L) L.local_id (fun _ _ _ _ => L.refl _ _))⟩

/-! ### Descending support on positive words -/

lemma Obj.leftInverse_map {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) (Obj.map f) :=
  fun x => by rw [Obj.map_map, h.id, Obj.map_id]

def Alpha.pre (A : Alpha K S') (f : S → S') : Alpha K S :=
  {p | (p.1,Obj.map f p.2) ∈ A}

lemma Alpha.finite_pre {A : Alpha K S'} {f : S → S'} {g : S' → S}
    (ha : A.Finite) (h : Function.LeftInverse g f) : (A.pre f).Finite := by
  refine (ha.image (fun p => (p.1,Obj.map g p.2))).subset ?_
  rintro ⟨n,x⟩ hx
  exact ⟨(n,Obj.map f x),hx, Prod.ext rfl (Obj.leftInverse_map h _)⟩

lemma word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} (hx : x ≠ 0) {A : Alpha K S'} {m : ℕ}
    (w : Obj.map f x ∈ Words A m) : x ∈ Words (A.pre f) m := by
  obtain ⟨I,_,l,o,hl,ho,len,e⟩ := w
  refine ⟨I,inferInstance,l,fun i => Obj.map g (o i),hl,?_,len,
    by rw [← map_prod,e]; exact Obj.leftInverse_map h _⟩
  intro i
  have sup : (o i).supp ⊆ (Obj.map f x).supp :=
    Obj.supp_of_dvd (by simpa using hx)
      (by rw [← e]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  rw [Obj.supp_map] at sup
  have fi : Set.EqOn (f ∘ g) id (o i).supp := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := sup ha
    exact congrArg f (h _)
  change (l i,Obj.map f (Obj.map g (o i))) ∈ A
  rw [Obj.map_map,Obj.map_congr fi,Obj.map_id]
  exact ho _

lemma DualBound.unmap {A : Set (Obj K S')} {B : Set (Obj K S)}
    {x : Obj K S} {f : S → S'} {c b : ℝ}
    (t : DualBound A c b (Obj.map f x))
    (g : ∀ y : Obj K S, y ≠ 0 → Obj.map f y ∈ A → y ∈ B) :
    DualBound B c b x := by
  let D := {y | Obj.map f y ∈ A}
  have u : DualBound D c b x :=
    fun _ _ L w e => t _ (L.map f) w (congrArg (Obj.map f) e)
  exact u.prune fun y h z _ => g y z h

lemma DualBound.word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} {A : Alpha K S'} {m : ℕ} {c b : ℝ}
    (t : DualBound (Words A m) c b (Obj.map f x)) :
    DualBound (Words (A.pre f) m) c b x :=
  t.unmap (fun _ z => TensorPrice.word_unmap h z)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Composition
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: amortized splicing and transactions

This file proves the part of the interface called `Laws.splice`,
and develops properties of transactions preparing for separation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {A B C : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}

def Rate (A : Alpha K S) (m : ℕ) (x : Obj K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ n in atTop,
        DualBound (Words D (m*n)) (c * (m*n : ℕ)) ((r+ε) * (m*n : ℕ)) (x^n)

/-- Replace all words in B: charge r per copy, plus slack, with
precision budget permitted to increase on short words. -/
def Elastic (A B : Alpha K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
        DualBound (Words D n) (c*N) (r*n + ε*N) x

lemma Elastic.empty (A : Alpha K S) (r : ℝ) : Elastic A ∅ r := by
  intro c _ ε he
  refine ⟨∅,Set.finite_empty,Set.empty_subset _,Eventually.of_forall ?_⟩
  intro N n _ x h
  cases n with
  | succ n =>
    rw [words_empty (Nat.succ_pos _)] at h
    exact h.elim
  | zero =>
    simp only [words_zero,Set.mem_singleton_iff] at h
    subst x
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact (DualBound.refl word_one _).mono Set.Subset.rfl le_rfl (by positivity)

lemma Elastic.union (h : Elastic A B r) (g : Elastic A C r) (hf : C.Finite) :
    Elastic A (B ∪ C) r := by
  obtain ⟨a,ha,light⟩ := words_light hf
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h (c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,hb,l⟩ := words_light fd
  obtain ⟨E,fe,se,u⟩ := g (c+b) (by positivity) (ε/2) (by positivity)
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [t,u] with N t u
  intro n hn x hx
  obtain ⟨i,j,rfl,y,hy,z,hz,rfl⟩ := word_union hx
  have hi : i ≤ N := by omega
  have hj : j ≤ N := by omega
  specialize t i hi y hy
  specialize u j hj z hz
  rw [add_mul] at t u
  refine (t.mul u ((light _ _ hz).mono (by gcongr))
    (fun _ h => (l _ _ h).mono (by gcongr))).mono ?_ le_rfl ?_
  · rintro _ ⟨_,p,_,q,rfl⟩
    exact word_mul (words_mono Set.subset_union_left p)
      (words_mono Set.subset_union_right q)
  · rw [Nat.cast_add]
    apply le_of_eq; ring

lemma Rate.elastic (h : Rate A m x r) (hc : Complete A)
    (hm : 0 < m) (hr : 0 ≤ r) : Elastic A {(m,x)} r := by
  intro c hpos ε he
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,e⟩ := u.powers
  obtain ⟨M,hM⟩ := exists_nat_gt (p/ε)
  rw [div_lt_iff₀ he, mul_comm _ ε] at hM
  have hMp : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM <;> linarith)
  obtain ⟨D,fd,sd,d⟩ := h (c*M) (by positivity) ε he
  obtain ⟨N₀,d'⟩ := eventually_atTop.1 d
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (M*N₀)] with N hN
  intro n hn y hy
  obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hy
  rcases le_total (M*k) N with z|z
  · refine (e k _).mono (words_mono Set.subset_union_right) le_rfl ?_
    calc
      _ ≤ ε * M * k := by gcongr
      _ = ε * (M*k : ℕ) := by push_cast <;> ring
      _ ≤ ε * N := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have big := Nat.le_of_mul_le_mul_left (hN.trans z) hMp
    refine (d' k big).mono (words_mono Set.subset_union_left) ?_ ?_
    · rw [mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (z.trans (Nat.mul_le_mul_left _ hk))) hpos.le
    · rw [add_mul]
      gcongr

lemma elastic_of (hc : Complete A) (hr : 0 ≤ r)
    (hf : B.Finite) (h : ∀ m x, (m,x) ∈ B → 0 < m → Rate A m x r) :
    Elastic A B r := by
  induction B,hf using Set.Finite.induction_on with
  | empty => exact Elastic.empty A r
  | @insert p B _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih (fun m y hy => h m y (Set.mem_insert_of_mem _ hy))
    rcases Nat.eq_zero_or_pos m with z|hm
    · subst m
      intro c hc ε he
      obtain ⟨D,f,s,t⟩ := ih c hc ε he
      refine ⟨D,f,s,?_⟩
      filter_upwards [t] with N t
      rintro n hn y ⟨I,fi,l,w,hl,hw,rfl,rfl⟩
      refine t _ hn _ ⟨I,fi,l,w,hl,fun i => ?_,rfl,rfl⟩
      rcases hw i with e|e
      · exact ((hl i).ne' (Prod.mk.inj e).1).elim
      · exact e
    · rw [← Set.singleton_union]
      exact ((h _ _ (Set.mem_insert _ _) hm).elastic hc hm hr).union ih hf

lemma rate_multiples (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨J,hJ,D,fd,sd,t⟩ := h (2*c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  obtain ⟨M,hM⟩ := exists_nat_gt ((p*J)/(ε/2))
  rw [div_lt_iff₀ (by positivity : 0 < ε/2), mul_comm _ (ε/2)] at hM
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (n₀*J),eventually_ge_atTop J,eventually_ge_atTop M]
    with N hn hn' hm'
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ :
      ∃ n i, N = J*n + i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨N/J,N%J,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ hJ,
      (Nat.le_div_iff_mul_le hJ).mpr hn, Nat.div_pos hn' hJ⟩
  subst N
  let L := m * (J*n+i)
  have bound : i ≤ J*n := le_trans hi.le (Nat.le_mul_of_pos_right _ hpos)
  rw [pow_add,zero_add]
  have prec :
      c * L + a * i ≤ (2*c+a) * (m * (J*n) : ℕ) := by
    rw [add_mul]
    apply add_le_add
    · have g : L ≤ 2 * (m * (J*n)) := by
        rw [two_mul, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
      rw [mul_comm 2 c,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact_mod_cast g
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (bound.trans (Nat.le_mul_of_pos_left _ hm))) ha
  refine (((t' n hmin).mono Set.Subset.rfl prec le_rfl).mul (v i _)
    (la.pow i) (lb _)).mono ?_ le_rfl ?_
  · rw [Nat.mul_add]
    rintro _ ⟨_,g,_,k,rfl⟩
    exact word_mul (words_mono Set.subset_union_left g)
      (words_mono Set.subset_union_right k)
  · calc
      _ ≤ ε/2 * L + ε/2 * L := by
        apply add_le_add
        · unfold L
          gcongr; omega
        · refine le_trans (b := p*J) (by gcongr) (hM.le.trans ?_)
          have : M ≤ L := hm'.trans (Nat.le_mul_of_pos_left _ hm)
          gcongr
      _ = ε * L := by ring

lemma rate_splice (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ B : Alpha K S, B.Finite ∧
        (∀ n y, (n,y) ∈ B → 0 < n → Rate A n y ε) ∧
        ∀ᶠ n in atTop,
          DualBound (Words B (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c hpos ε he
  obtain ⟨J,hJ,B,fb,g,t⟩ := h c hpos (ε/3) (by positivity)
  obtain ⟨D,fd,sd,u⟩ := elastic_of hc (by positivity : 0 ≤ ε/3) fb g
    c hpos (ε/3) (by positivity)
  obtain ⟨N,u'⟩ := eventually_atTop.mp u
  refine ⟨J,hJ,D,fd,sd,?_⟩
  filter_upwards [t,eventually_ge_atTop N] with n tn hn
  have hl : N ≤ m*(J*n) :=
    (hn.trans (Nat.le_mul_of_pos_left _ hJ)).trans (Nat.le_mul_of_pos_left _ hm)
  exact (tn.trans (u' _ hl _ le_rfl)).mono Set.Subset.rfl le_rfl (by apply le_of_eq; ring)

lemma Rate.mono {s : ℝ} (h : Rate A m x r) (f : A ⊆ B) (g : r ≤ s) :
    Rate B m x s := by
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨D,fd,sd.trans f,t.mono fun _ tn => tn.mono Set.Subset.rfl le_rfl (by gcongr)⟩

lemma Single.rate (h : Single A m x (r*m)) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  refine ⟨D,fd,sd,Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_⟩
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith

lemma rate_zero (A : Alpha K S) (m : ℕ) : Rate A m 0 0 :=
  (Single.zero _ _ _).rate

variable {U V W : Set (Obj K S)}

lemma buy_iff : AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  · intro h c _ ε he
    simpa only [one_mul,zero_add] using h c ε he
  · intro h c ε he
    obtain ⟨D,fd,sd,t⟩ := h (max 1 c) (lt_of_lt_of_le one_pos (le_max_left ..)) ε he
    simp only [one_mul,zero_add] at t
    refine ⟨D,fd,sd,t.mono fun _ tn => tn.mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl⟩

lemma AsymptoticSpan.zero (V : Set (Obj K S)) : AsymptoticSpan 0 V := buy_iff.mpr (rate_zero _ _)

lemma AsymptoticSpan.mono (h : AsymptoticSpan x U) (g : U ⊆ V) : AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).mono (Packets.mono g) le_rfl)

lemma AsymptoticSpan.res (h : ∃ y ∈ V, y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  rw [zero_mul]
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V ^ 1, y.Res x by simpa

/-- Scale lengths in an alphabet. -/
def pad (k : ℕ) (A : Alpha K S) : Alpha K S :=
  (fun p => (k*p.1,p.2)) '' A

lemma words_pad {k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩

/-! ### Transactions -/

lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩

lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩

lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩

lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩

def Dominated (U V : Set (Obj K S)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x

lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩

lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩

lemma Dominated.pow (h : Dominated U V) (n : ℕ) : Dominated (U^n) (V^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    rintro _ ⟨_,a,_,b,rfl⟩
    obtain ⟨_,p,g⟩ := ih a
    obtain ⟨_,q,j⟩ := h b
    exact ⟨_,Set.mul_mem_mul p q,g.mul j⟩

lemma Dominated.tx (h : Dominated U V) : AsymptoticOrder U V := by
  intro _ _ _ f m x hx s z g
  obtain ⟨y,hy,r⟩ := (h.map f).pow m hx
  exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hy,
    ((Obj.Res.refl _).mul r).trans g⟩

lemma AsymptoticOrder.of_sub (h : U ⊆ V) : AsymptoticOrder U V := (Dominated.of_sub h).tx

lemma AsymptoticOrder.smaller {U' : Set (Obj K S)} (h : AsymptoticOrder U V) (g : U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x (Set.pow_subset_pow_left (Set.image_mono g) hx)

lemma AsymptoticOrder.pow (h : AsymptoticOrder U V) (n : ℕ) : AsymptoticOrder (U^n) (V^n) := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _

/-! ### Exact sum-of-restrictions tickets -/

/-- Express x as sum of restrictions, with controlled bit count. -/
def Supplied (x : Obj K S) (V : Set (Obj K S)) (p : ℝ) : Prop :=
  ∃ (r : Raw K S), r.obj = x ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), bits J ≤ p ∧
      ∃ t : J → r.X → K, (∀ i, r.val i = ∑ j, t j i) ∧
        ∀ j, ∃ y ∈ V, y.Res (Raw.of r.lay (t j)).obj

namespace Supplied

variable {p q : ℝ} {y : Obj K S}

lemma of_mem (h : x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨r,rfl,Unit,inferInstance,inferInstance,(bits_subsingleton _).le,
    fun _ => r.val,by simp,fun _ => ⟨_,h,.refl _⟩⟩

lemma mul (h : Supplied x U p) (g : Supplied y V q) : Supplied (x*y) (U*V) (p+q) := by
  obtain ⟨r,rfl,I,_,_,a,t,e,f⟩ := h
  obtain ⟨s,rfl,J,_,_,b,w,d,g⟩ := g
  refine ⟨r.prod s,rfl,I×J,inferInstance,inferInstance,?_,
    fun ij => tmul (t ij.1) (w ij.2),?_,?_⟩
  · rw [bits_prod]; exact add_le_add a b
  · rintro ⟨i,j⟩
    change r.val i * s.val j = _
    rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  · rintro ⟨i,j⟩
    obtain ⟨_,h,r⟩ := f i
    obtain ⟨_,k,s⟩ := g j
    exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩

lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) (p*m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,mul_zero]
    exact of_mem rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

lemma res (h : Supplied x U p) (z : x.Res y) : Supplied y U p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  refine ⟨s,rfl,I,inferInstance,inferInstance,b,
    fun j i => ∑ k, t j k * a (k,i),?_,?_⟩
  · intro i
    simp only [e,d,Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro j
    obtain ⟨_,h,z⟩ := g j
    exact ⟨_,h,z.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩

lemma single (h : Supplied x (V^m) p) (hm : 0 < m) :
    Single (Packets V) m x p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  refine Single.mono
    (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa using d)
      (fun j => Single.atom (A := Packets V) (g j) hm))
    Set.Subset.rfl ?_
  simpa using b

lemma overhead (x : Obj K S) : ∃ R : ℝ, 0 ≤ R ∧ Supplied x 1 R := by
  by_cases z : x = 0
  · subst x
    exact ⟨0,le_rfl,(of_mem (show (1 : Obj K S) ∈ (1 : Set _) from rfl)).res (.zero _)⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := let ⟨i,_⟩ := Raw.exists_ne z; ⟨i⟩
  exact ⟨bits r.X,bits_nonneg _,r,rfl,r.X,inferInstance,inferInstance,le_rfl,
    fun j i => r.val j * (if i = j then 1 else 0),by simp,
    fun j => ⟨1,rfl,Obj.Res.pure one_ne_zero
      ((r.lay.pure_const _).mul
        (Layout.pure_eq (M := r.lay) r.lay.local_id (fun _ _ _ _ => r.lay.refl _ _)))⟩⟩

end Supplied

/-! ### Clearing a catalyst -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Menu
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

structure Menu (K S : Type) [Field K] where
  carrier : Set (Obj K S)
  finite' : carrier.Finite
  live' : Live carrier

namespace Menu

variable {x y : Obj K S}

instance instSetLikeObj : SetLike (Menu K S) (Obj K S) where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

@[ext]
lemma ext {m n : Menu K S} (h : ∀ x, x ∈ m ↔ x ∈ n) : m = n :=
  SetLike.ext h

lemma finite (m : Menu K S) : (m : Set (Obj K S)).Finite := m.2

lemma live (m : Menu K S) : Live (m : Set (Obj K S)) := m.3

lemma nonempty (m : Menu K S) : (m : Set (Obj K S)).Nonempty :=
  let ⟨_,h,_⟩ := m.live; ⟨_,h⟩

instance instNonemptySubtypeObjMem (m : Menu K S) : Nonempty m := m.nonempty.to_subtype
instance instFintypeSubtypeObjMem (m : Menu K S) : Fintype m := m.finite.fintype

instance instPartialOrder : PartialOrder (Menu K S) := PartialOrder.lift _ SetLike.coe_injective
instance instMax : Max (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.union n.finite, m.live.mono Set.subset_union_left⟩⟩
instance instSemilatticeSup : SemilatticeSup (Menu K S) :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)

@[simp]
lemma coe_sup (m n : Menu K S) : ↑(m ⊔ n) = (m : Set (Obj K S)) ∪ ↑n := rfl

@[simp]
lemma mem_sup {m n : Menu K S} : x ∈ m ⊔ n ↔ x ∈ m ∨ x ∈ n := Iff.rfl

def single (x : Obj K S) (h : x ≠ 0) : Menu K S :=
  ⟨{x},Set.finite_singleton _,Live.singleton h⟩

@[simp] lemma coe_single (hx : x ≠ 0) : (single x hx : Set (Obj K S)) = {x} := rfl

@[simp] lemma mem_single (hx : x ≠ 0) : y ∈ single x hx ↔ y = x := Iff.rfl

instance instOne : One (Menu K S) := ⟨single 1 one_ne_zero⟩
instance instMul : Mul (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.mul n.finite, m.live.mul n.live⟩⟩

instance instPowNat : Pow (Menu K S) ℕ :=
  ⟨fun m n => ⟨_, finite_pow m.finite n, m.live.pow n⟩⟩

instance instCommMonoid : CommMonoid (Menu K S) :=
  SetLike.coe_injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma coe_one : (↑(1 : Menu K S) : Set (Obj K S)) = 1 := rfl
@[simp] lemma mem_one : x ∈ (1 : Menu K S) ↔ x = 1 := Iff.rfl
@[simp] lemma coe_mul (m n : Menu K S) : ↑(m*n) = (m : Set (Obj K S)) * (n : Set (Obj K S)) := rfl
@[simp] lemma coe_pow (m : Menu K S) (n : ℕ) :
    (↑(m^n) : Set (Obj K S)) = (m : Set (Obj K S)) ^ n := rfl
lemma mul_mem {m n : Menu K S} (hx : x ∈ m) (hy : y ∈ n) : x*y ∈ m*n :=
  Set.mul_mem_mul hx hy

/-- Site map, acting on menus. -/
def map (f : S → S') : Menu K S →* Menu K S' where
  toFun m := ⟨_, m.finite.image _, m.live.map f⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one, map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)

@[simp] lemma coe_map (f : S → S') (m : Menu K S) :
    (map f m : Set (Obj K S')) = Obj.map f '' (m : Set (Obj K S)) := rfl

lemma mem_map {f : S → S'} {m : Menu K S} {y : Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl

/-- Bundled-menu transactions. -/
def R (m n : Menu K S) := AsymptoticOrder (m : Set (Obj K S)) n

end Menu

namespace Price

/-- Cost of a menu: maximum of the costs. -/
def pay (p : Price K S) (m : Menu K S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : m => p x)

lemma pay_continuous (m : Menu K S) : Continuous (fun p : Price K S => p.pay m) :=
  Continuous.finset_sup'_apply _ fun _ _ => continuous_eval _

variable (p : Price K S) {x : Obj K S}

lemma pay_le {m : Menu K S} {a : ℝ} : p.pay m ≤ a ↔ ∀ x ∈ m, p x ≤ a := by
  simp [pay]

lemma le_pay {m : Menu K S} (hx : x ∈ m) : p x ≤ p.pay m :=
  p.pay_le.mp le_rfl x hx

lemma pay_achieve (m : Menu K S) : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max (fun i : m => p i)
  have b : p.pay m ≤ p x := p.pay_le.mpr (fun _ h => hx' ⟨_,h⟩)
  by_cases z : x = 0
  · obtain ⟨y,hy,zy⟩ := m.live
    rw [z,p.zero] at b
    exact ⟨_,hy,zy,le_antisymm (b.trans (p.nonneg y)) (p.le_pay hy)⟩
  · exact ⟨_,hx,z,le_antisymm b (p.le_pay hx)⟩

@[simp]
lemma pay_single (h : x ≠ 0) : p.pay (Menu.single x h) = p x :=
  let ⟨_,h',_,e⟩ := p.pay_achieve (Menu.single x h)
  e.trans (congrArg p h')

lemma pay_nonneg (m : Menu K S) : 0 ≤ p.pay m :=
  let ⟨x,h⟩ := m.nonempty; (p.nonneg x).trans (p.le_pay h)

lemma pay_le_pay {m n : Menu K S} :
    p.pay m ≤ p.pay n ↔ ∀ x ∈ m, ∃ y ∈ n, p x ≤ p y := by
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  refine ⟨fun h _ hx => ⟨y,hy,(p.le_pay hx).trans (h.trans e.le)⟩, fun h =>
    p.pay_le.mpr (fun x hx => ?_)⟩
  obtain ⟨_,hz,k⟩ := h x hx
  exact k.trans (p.le_pay hz)

lemma pay_tx {m n : Menu K S} (h : AsymptoticOrder (m : Set (Obj K S)) n) : p.pay m ≤ p.pay n :=
  p.pay_le_pay.mpr (fun _ hx =>
    p.tx n.finite n.live (h.smaller (Set.singleton_subset_iff.mpr hx)))

lemma pay_mono : Monotone p.pay :=
  fun _ _ h => p.pay_tx (AsymptoticOrder.of_sub h)

@[simp] lemma pay_mul (m n : Menu K S) : p.pay (m*n) = p.pay m + p.pay n := by
  apply le_antisymm
  · rw [pay_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (p.mul_le x y).trans (add_le_add (p.le_pay hx) (p.le_pay hy))
  · obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
    obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
    rw [ex,ey,← p.mul zx zy]
    exact p.le_pay (Menu.mul_mem hx hy)

@[simp] lemma pay_sup (m n : Menu K S) : p.pay (m ⊔ n) = max (p.pay m) (p.pay n) := by
  refine le_antisymm (p.pay_le.mpr ?_)
    (max_le (p.pay_mono le_sup_left) (p.pay_mono le_sup_right))
  rintro x (h | h)
  · exact le_max_of_le_left (p.le_pay h)
  · exact le_max_of_le_right (p.le_pay h)

/-- Prices induce tropical prices. -/
lemma tropical : Tropical.IsPrice Menu.R p.pay := ⟨p.pay_tx, p.pay_mul, p.pay_sup⟩

@[simp] lemma pay_one : p.pay 1 = 0 := p.tropical.one

@[simp] lemma pay_pow (m : Menu K S) (n : ℕ) : p.pay (m^n) = n * p.pay m :=
  p.tropical.pow _ _

@[simp]
lemma pay_pull (f : S' → S) (m : Menu K S') :
    (p.pull f).pay m = p.pay (Menu.map f m) := by
  refine le_antisymm ((p.pull f).pay_le.mpr (fun x hx => ?_)) (p.pay_le.mpr ?_)
  · rw [pull_apply]
    exact p.le_pay (Menu.mem_map.mpr ⟨x,hx,rfl⟩)
  · rintro _ ⟨_,hx,rfl⟩
    exact (p.pull f).le_pay hx

@[simp]
lemma pay_scale (c : ℝ) (hc : 0 ≤ c) (m : Menu K S) : (p.scale c hc).pay m = c * p.pay m := by
  apply le_antisymm
  · exact (p.scale c hc).pay_le.mpr
      (fun _ hx => mul_le_mul_of_nonneg_left (p.le_pay hx) hc)
  · obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
    rw [e]
    exact (p.scale c hc).le_pay hx

@[simp]
lemma pay_zero (m : Menu K S) : (0 : Price K S).pay m = 0 :=
  let ⟨_,_,_,e⟩ := (0 : Price K S).pay_achieve m; e

lemma ext_pay {p q : Price K S} (e : ∀ m, p.pay m = q.pay m) : p = q := by
  ext x
  by_cases h : x = 0
  · simp [h]
  · simpa using e (Menu.single x h)

end Price

/-! ### Unbundling tropical prices

A nonzero singleton sub-menu achieves the menu price: throw
away zero, then induct on the remaining possibilities.
-/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boundary coupons

We allow all three resources to be menus.
A penalty is obtained by a difference of pay functions,
zero at a reference price but arbitrarily high away from it
(on a normalized cross section outside a neighborhood).
Contrast also `Tensor/Flat/Compact` on probes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open TensorPrice
open Filter Topology

set_option maxHeartbeats 50000

variable {K S : Type} [Field K]

lemma separate_of_lt {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (x : Menu K S) (lt : p.pay x < q.pay x) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨r, hr, lr⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right pos).mpr lt)
  let a : ℚ≥0 := ⟨r, by
    exact_mod_cast (div_nonneg (p.pay_nonneg _) pos.le).trans hr.le⟩
  have ad : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
  rw [show (r:ℝ) = (a:ℝ) by simp [a], NNRat.cast_def] at hr lr
  rw [div_lt_div_iff₀ pos ad] at hr
  rw [div_lt_div_iff₀ ad pos] at lr
  refine ⟨x^a.den, base^a.num, ?_, ?_⟩
  · rwa [p.pay_pow, p.pay_pow, mul_comm]
  · rwa [q.pay_pow, q.pay_pow, ← same, mul_comm _ (q.pay x)]

lemma separate {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (ne : p ≠ q) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt Price.ext_pay ne)
  rcases lt_or_gt_of_ne hx with lt|gt
  · exact separate_of_lt base same pos x lt
  obtain ⟨y, z, h, g⟩ := separate_of_lt base same.symm (pos.trans_eq same) x gt
  exact ⟨z, y, g, h⟩

theorem penalty (p : Price K S) (base : Menu K S) (pos : 0 < p.pay base)
    {R : Set (Price K S)} (compact : IsCompact R)
    (norm : ∀ q ∈ R, q.pay base = p.pay base)
    (away : p ∉ R)
    {f : Price K S → ℝ} (cont : Continuous f) :
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ R, f q ≤ q.pay y - q.pay x := by
  refine compact.induction_on (p:=fun s =>
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ s, f q ≤ q.pay y - q.pay x) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, rfl, fun _ => le_rfl, by simp⟩
  · rintro s t le ⟨x,y,h,g,k⟩
    exact ⟨x,y,h,g, fun _ hq => k _ (le hq)⟩
  · rintro s t ⟨x,y,h,g,k⟩ ⟨x',y',h',g',k'⟩
    refine ⟨x*x', y*y', by simp [h,h'], fun q => ?_, fun q hq => ?_⟩
    · rw [q.pay_mul, q.pay_mul]
      exact add_le_add (g _) (g' _)
    · rw [q.pay_mul, q.pay_mul]
      rcases hq with hq | hq
      · linarith only [k _ hq, g' q]
      · linarith only [k' _ hq, g q]
  · intro q hq
    obtain ⟨y,x,h,g⟩ := separate base (norm q hq).symm pos (by rintro rfl; contradiction)
    obtain ⟨n, hn⟩ := exists_nat_gt (f q / (q.pay y - q.pay x))
    rw [div_lt_iff₀ (by exact sub_pos.mpr g), mul_sub] at hn
    let z := x^n ⊔ y^n
    have loc : f q < q.pay z - q.pay (x^n) := by
      simp only [z, q.pay_sup, q.pay_pow]
      exact hn.trans_le (sub_le_sub (le_max_right ..) le_rfl)
    refine ⟨{q | f q < q.pay z - q.pay (x^n)}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt cont ((Price.pay_continuous z).sub
          (Price.pay_continuous (x^n)))).mem_nhds loc),
      x^n, z, ?_, fun q => q.pay_mono le_sup_left, fun _ e => le_of_lt e⟩
    simp only [z, p.pay_sup, p.pay_pow]
    exact (max_eq_left (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n))).symm

variable [Finite S]

def ruler : Menu K S :=
  Menu.single (Raw.label K id (Fin 2)).obj (Raw.label_ne _ _ _)

lemma ruler_pay (p : Price K S) : p.pay ruler = p.width id :=
  p.pay_single _

lemma width_cont : Continuous (fun p : Price K S => p.width id) :=
  Price.continuous_eval _

/-- Inner/outer alternative on a boundary price, in terms of
three menu resources (demand, credit, yield). -/
def BoundaryBound (U : Set (Price K S)) (γ R : ℝ) (D C Y : Menu K S) (q : Price K S) : Prop :=
  (∃ (t : ℝ) (ht : 0 < t), q.scale t ht.le ∈ U ∧
    t * q.pay D ≤ t * q.pay C + (γ - 1) ∧
    t * q.pay C + (γ - 10) ≤ t * q.pay Y)
    ∨ (q.pay D ≤ q.pay C ∧ q.pay C + R * q.width id ≤ q.pay Y)

namespace BoundaryBound

variable {p : Price K S} {U : Set (Price K S)} {γ R : ℝ} {D C Y : Menu K S}

lemma unscale {t : ℝ} (ht : 0 < t) (h : BoundaryBound U γ R D C Y (p.scale t ht.le)) :
    BoundaryBound U γ R D C Y p := by
  rcases h with ⟨u, hu, mem, d, y⟩ | ⟨d,y⟩
  · left
    have eq : p.scale (u*t) (mul_pos hu ht).le =
        (p.scale t ht.le).scale u hu.le := by
      ext
      simp [mul_assoc]
    refine ⟨u*t, mul_pos hu ht, by rwa [eq], ?_, ?_⟩
    · simpa only [Price.pay_scale, mul_assoc] using d
    · simpa only [Price.pay_scale, mul_assoc] using y
  · right
    simp only [Price.pay_scale, Price.width_scale] at d y
    refine ⟨(mul_le_mul_iff_right₀ ht).mp d, (mul_le_mul_iff_right₀ ht).mp ?_⟩
    rwa [mul_add, mul_left_comm t R]

variable [Laws]

lemma all {w : ℝ} (hw : 0 < w) (h : ∀ q : Price K S, q.width id = w → BoundaryBound U γ R D C Y q)
    (p : Price K S) : BoundaryBound U γ R D C Y p := by
  rcases (p.width_nonneg id).eq_or_lt with he | hp
  · have zero : p = 0 := by
      ext x
      rw [Price.zero_apply]
      apply le_antisymm _ (p.nonneg _)
      obtain ⟨r, rfl⟩ := x.exists_rep
      exact (Laws.cost p r id (by simp)).trans (by rw [← he, zero_mul])
    right
    rw [← he, zero]
    simp
  · exact unscale (div_pos hw hp)
      (h _ (by rw [Price.width_scale, div_mul_cancel₀ _ hp.ne']))

end BoundaryBound

lemma compact_slice [Laws] (w : ℝ) :
    IsCompact {p : Price K S | p.width id = w} :=
  (Laws.compact (fun _ _ => w)).of_isClosed_subset
    (isClosed_eq width_cont continuous_const)
    (fun p hp a b => (Laws.d_width p id a b).trans (le_of_eq hp))

omit [Finite S] in
lemma seed_coupon (p : Price K S) {γ : ℝ} (hg : 0 ≤ γ)
    {a b : S} (one : p.d a b = 1) :
    ∃ d c y : Menu K S, p.pay y < p.pay d ∧
      p.pay d < p.pay c + (γ - 1) ∧ p.pay c + (γ - 10) < p.pay y := by
  let A := Menu.single (Raw.edge K a b (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  have anchor : p.pay A = 1 := (p.pay_single _).trans one
  refine ⟨A^(⌊γ⌋₊+1), A^4, A^⌊γ⌋₊, ?_⟩
  simp only [p.pay_pow, anchor, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨lt_add_one _, by linarith only [Nat.floor_le hg],
    by linarith only [Nat.lt_floor_add_one γ]⟩

theorem coupons [Laws] (p : Price K S) {a b : S} (one : p.d a b = 1)
    {U : Set (Price K S)} (mem : U ∈ 𝓝 p)
    {γ : ℝ} (hg : 0 ≤ γ) (R : ℝ) :
    ∃ D C Y : Menu K S, p.pay Y < p.pay D ∧ ∀ q, BoundaryBound U γ R D C Y q := by
  have pos : 0 < p.width id :=
    (lt_of_lt_of_eq zero_lt_one one.symm).trans_le (Laws.d_width p id a b)
  obtain ⟨d,c,y, gap, hd, hy⟩ := seed_coupon p hg one
  let near := U ∩ {q | q.pay d < q.pay c + (γ - 1) ∧ q.pay c + (γ - 10) < q.pay y}
  have near_mem : near ∈ 𝓝 p := by
    refine inter_mem mem (inter_mem ?_ ?_)
    · exact (isOpen_lt (Price.pay_continuous d)
        ((Price.pay_continuous c).add continuous_const)).mem_nhds hd
    · exact (isOpen_lt ((Price.pay_continuous c).add continuous_const)
        (Price.pay_continuous y)).mem_nhds hy
  obtain ⟨N, sub, opn, pin⟩ := mem_nhds_iff.mp near_mem
  have cont : Continuous (fun q : Price K S =>
      max (q.pay d - q.pay c) (q.pay c + R*q.width id - q.pay y)) :=
    ((Price.pay_continuous d).sub (Price.pay_continuous c)).max
      (((Price.pay_continuous c).add (continuous_const.mul width_cont)).sub
        (Price.pay_continuous y))
  obtain ⟨x,z, eq, mono, big⟩ := penalty p ruler (by rwa [ruler_pay])
    ((compact_slice (p.width id)).diff opn)
    (fun _ h => by rw [ruler_pay, ruler_pay]; exact h.1) (fun h => h.2 pin) cont
  refine ⟨d*x*x, c*x*z, y*z*z, ?_, BoundaryBound.all pos (fun q norm => ?_)⟩
  · simp only [p.pay_mul, eq]
    linarith only [gap]
  · by_cases h : q ∈ N
    · obtain ⟨mem, low, high⟩ := sub h
      left
      have e : q.scale 1 zero_le_one = q := by ext; simp
      refine ⟨1, zero_lt_one, by rwa [e], ?_, ?_⟩
      · simp only [q.pay_mul, one_mul]
        linarith only [low, mono q]
      · simp only [q.pay_mul, one_mul]
        linarith only [high, mono q]
    · obtain ⟨low, high⟩ := max_le_iff.mp (big q ⟨norm,h⟩)
      right
      simp only [q.pay_mul]
      exact ⟨by linarith only [low], by linarith only [high]⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Signs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor

variable {S X Y : Type} [Fintype X] [Fintype Y]

variable {I : Type} [Fintype I]

theorem tint_atom (s : S) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ h
  exact ⟨c, d, by simpa using hc, fun j => ⟨(Layout.at_atom s _).pure, hd j⟩⟩

variable {L : Layout S X} {M : Layout S Y}

theorem tint [Fintype S] [Nonempty X] (L : Layout S X) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion L (n ^ Fintype.card S) := by
  classical
  let (s : S) := Fintype.ofFinite (L.Leg s)
  have h' (s) : Fintype.card (L.Leg s) < 2 ^ n :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ (L.coord_surjective s)) h
  exact (tint_pi _ (fun s => tint_atom s n (h' s))).pull L.legEquiv L.local_legEquiv

variable {K : Type} [Field K] [Fintype S]

/-- Decompose the power of a pure tensor into polynomially many pure
indicator tensors. -/
theorem mask_pow {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℤ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, (L.pow n).Pure (mask i)) ∧
      (∀ i z, mask i z = 0 ∨ mask i z = 1) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℤ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, by intros; unfold mask; split <;> simp⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · let gate (s : S) (z) : ℤ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)).symm

theorem tint_pow [Nonempty X] (L : Layout S X) (n : ℕ) :
    SignExpansion (L.pow n) ((n + 1) ^ (Fintype.card X * Fintype.card S)) := by
  rw [pow_mul]
  apply tint
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (Fintype.card X * n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm _ 1, add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) (Fintype.card X)

/-- Decompose a restriction kernel at a power into a linear combination
of few digit kernels benign on a given stack: Frobenius cost at most
square root of **output** dimension.

First mask (decompose the kernel power, before applied to anything,
as a combination of pure indicator masks). Then tint with respect to
the masked input, stacked also over all output coordinates.
-/
theorem benign_power [Nonempty X] {m : X × Y → K}
    (hm : (L.prod M).Pure m) (n : ℕ) (f : I → (Fin n → X) → ℂ) :
    ∃ (J : Type) (_ : Fintype J),
      Fintype.card J ≤ (n + 1) ^ (Fintype.card (X × Y) + Fintype.card X * Fintype.card S) ∧
      ∃ (c : J → K) (d : J → (Fin n → X) × (Fin n → Y) → ℤ),
        (∀ x y, ∏ j, m (x j, y j) = ∑ b, c b * d b (x, y)) ∧
        ∀ b, ((L.pow n).prod (M.pow n)).Pure (d b) ∧
          ∑ i, ∑ y, ‖∑ x, f i x * d b (x, y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B, tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g (b : B) (z : I × (Fin n → Y)) (x) :=
    f z.1 x * mask b (fun j => (x j, z.2 j))
  choose c d hc h using (fun b => tint_pow L n _ (g b))
  let J := B × Fin ((n + 1) ^ (Fintype.card X * Fintype.card S))
  let D (a : J) (z : (Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 (fun j => (z.1 j, z.2 j))
  refine ⟨J, inferInstance, ?_, (fun a => r a.1 * c a.1 a.2), D,
    fun x y => ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa [J, pow_add] using Nat.mul_le_mul_right
      ((n+1) ^ (Fintype.card X * Fintype.card S)) hB
  · rw [Fintype.sum_prod_type]
    refine (hmask (fun j => (x j, y j))).trans (Finset.sum_congr rfl fun b _ => ?_)
    have one : (1 : K) = ↑(∑ t, c b t * d b t x) := by rw [hc, Int.cast_one]
    rw [← mul_one (r b), one, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D, Int.cast_mul, mul_assoc]
  · exact ((h a.1 a.2).1.pull ((L.pow n).local_fst (M.pow n))).mul
      ((hpur a.1).pull (fun s _ _ e j => ⟨e.1 j, e.2 j⟩))
  · have act (i y x) : f i x * D a (x, y) = d a.1 a.2 x * g a.1 (i, y) x := by
      simp only [D, g, Int.cast_mul] <;> ring
    simp_rw [act]
    have cost := (h a.1 a.2).2
    simp only [Fintype.sum_prod_type] at cost
    refine cost.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun y _ =>
      (show ∑ x, ‖g a.1 (i, y) x‖ ^ 2 ≤ ∑ x, ‖f i x‖ ^ 2 from
        Finset.sum_le_sum fun x _ => ?_)).trans (by simp)
    rcases hd a.1 (fun j => (x j, y j)) with e|e
    · simp [g, e]
    · simp [g, e]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Span
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local expansions and bounds on the span of tensors
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

/-- Payout eligibility (on a tensor and an integer weight). -/
abbrev WeightTest (K S : Type) [Field K] := Obj K S → ℤ → Prop

/-- Local decompositions with mass at most `a` and at most `2^b` terms. -/
def LocalExpansion (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  IntegralEntries v ∧ ∃ u : LocalIndex K → ℝ, tax u ≤ a ∧
  ∀ t, ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (w : I → X → K) (j : I → ℤ),
      (∀ x, v x = ∑ i, w i x) ∧
      ∀ i, LocalBound t (w i) (u t + j i) ∧
        ((Raw.of L (w i)).obj ≠ 0 → W (Raw.of L (w i)).obj (j i))

/-- The tensor is spanned by at most `2^b` tensors with local expansions.
The allowed mass increases by the logarithm of the dimension. -/
def SpanBound (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (c : I → K) (y : I → X → K),
      (∀ x, v x = ∑ i, c i * y i x) ∧
      ∀ i, LocalExpansion L (y i) (a + bits X) b W

/-- The span bound holds for every representative. -/
def HasSpanBound (r : Obj K S) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∀ ⦃X⦄ [Fintype X] (L : Layout S X) (v : X → K),
    (Raw.of L v).obj = r → SpanBound L v a b W

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {a b a' b' : ℝ} {W W' W'' : WeightTest K S}

namespace LocalExpansion

theorem mono (h : LocalExpansion L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : LocalExpansion L v a' b' W' := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨hv, u, hu.trans ea, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, j, e, g⟩ := h t
  exact ⟨I, tI, hi.trans (two_mono eb), w, j, e,
    fun i => ⟨(g i).1, fun h => ew _ _ ((g i).2 h)⟩⟩

theorem trivial (hv : IntegralEntries v) (h : ∀ t, LocalBound t v a)
    (hw : W (Raw.of L v).obj 0) : LocalExpansion L v a 0 W := by
  refine ⟨hv, (fun _ => a), (tax_const a).le, fun t => ?_⟩
  exact ⟨Unit, inferInstance, by simp, (fun _ => v), (fun _ => 0),
    by simp, fun _ => ⟨by simpa using h t, fun _ => hw⟩⟩

theorem prod (hv : LocalExpansion L v a b W) (hz : LocalExpansion M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    LocalExpansion (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  obtain ⟨hv, u, hu, h⟩ := hv
  obtain ⟨hz, u', hu', h'⟩ := hz
  refine ⟨hv.prod hz, _, (tax_add u u').le.trans (add_le_add hu hu'), fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, e, g⟩ := h t
  obtain ⟨J, tJ, hj, w', j, e', g'⟩ := h' t
  refine ⟨I × J, inferInstance, ?_,
    (fun p => tmul (w p.1) (w' p.2)), (fun p => i p.1 + j p.2), fun x => ?_,
    fun p => ⟨?_, ?_⟩⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · dsimp only
    rw [Int.cast_add, add_add_add_comm]
    exact (g _).1.prod (g' _).1
  · let x := (Raw.of L (w p.1)).obj
    let y := (Raw.of M (w' p.2)).obj
    intro hn
    change x * y ≠ 0 at hn
    exact hw x _ y _ ((g _).2 (left_ne_zero_of_mul hn)) ((g' _).2 (right_ne_zero_of_mul hn)) hn

theorem comap (h : LocalExpansion L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    LocalExpansion M (v ∘ e) a b W := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨fun y => hv _, u, hu, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, f, g⟩ := h t
  refine ⟨I, tI, hi, (fun k => w k ∘ e), i, fun y => f _, fun k => ⟨(g k).1.comap e, ?_⟩⟩
  have eq : (Raw.of M (w k ∘ e)).obj = (Raw.of L (w k)).obj :=
    Raw.obj_eq.mpr (.inl ⟨e, he, fun _ => rfl⟩)
  simpa only [eq] using (g k).2

end LocalExpansion

namespace SpanBound

theorem zero : SpanBound L (0 : X → K) a b W :=
  ⟨Empty, inferInstance, by simp <;> positivity, Empty.elim, Empty.elim,
    by simp, fun i => i.elim⟩

theorem mono (h : SpanBound L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : SpanBound L v a' b' W' := by
  obtain ⟨I, tI, hi, c, y, e, g⟩ := h
  exact ⟨I, tI, hi.trans (two_mono eb), c, y, e,
    fun i => (g i).mono (by gcongr) eb ew⟩

theorem prod [Nonempty X] [Nonempty Y]
    (hv : SpanBound L v a b W) (hz : SpanBound M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    SpanBound (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  obtain ⟨I, tI, hi, c, w, e, g⟩ := hv
  obtain ⟨J, tJ, hj, c', w', e', g'⟩ := hz
  refine ⟨I × J, inferInstance, ?_, (fun p => c p.1 * c' p.2),
    (fun p => tmul (w p.1) (w' p.2)), fun x => ?_, fun p => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · rw [bits_prod, add_add_add_comm]
    exact (g _).prod (g' _) hw

theorem comap (h : SpanBound L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    SpanBound M (v ∘ e) a b W := by
  obtain ⟨I, tI, hi, c, y, f, g⟩ := h
  refine ⟨I, tI, hi, c, (fun i => y i ∘ e), fun _ => f _, fun i => ?_⟩
  rw [bits_congr e]
  exact (g i).comap e he

theorem liquid (h : SpanBound L v a b W) :
    HasSpanBound (Raw.of L v).obj a b W := by
  intro Y _ M z eq
  rcases Raw.obj_eq.mp eq with ⟨e, he, hz⟩|⟨hz, _⟩
  · rw [show z = v ∘ e from funext hz]
    exact h.comap e he
  · rw [show z = 0 from hz]
    exact zero

end SpanBound

namespace HasSpanBound

variable {x y : Obj K S}

theorem mono (h : HasSpanBound x a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : HasSpanBound x a' b' W' :=
  fun ⦃_⦄ _ L v e => (h L v e).mono ea eb ew

theorem zero : HasSpanBound (0 : Obj K S) a b W := by
  intro X _ L v e
  rw [show v = 0 from Raw.obj_zero.mp e]
  exact SpanBound.zero

theorem one (hw : W 1 0) : HasSpanBound (1 : Obj K S) 0 0 W := by
  apply SpanBound.liquid (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
  refine ⟨Unit, inferInstance, by simp, (fun _ => 1), (fun _ => (Raw.one K S).val),
    by simp, fun _ => ?_⟩
  rw [bits_subsingleton, add_zero]
  exact LocalExpansion.trivial (fun _ => isIntegral_one) (fun _ => LocalBound.unit _) hw

theorem mul (hx : HasSpanBound x a b W) (hy : HasSpanBound y a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    HasSpanBound (x*y) (a+a') (b+b') W'' := by
  by_cases e : x*y = 0
  · rw [e]; exact zero
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have : Nonempty r.X := ⟨(Raw.exists_ne (left_ne_zero_of_mul e)).choose⟩
  have : Nonempty s.X := ⟨(Raw.exists_ne (right_ne_zero_of_mul e)).choose⟩
  exact ((hx r.lay r.val rfl).prod (hy s.lay s.val rfl) hw).liquid

end HasSpanBound

section LocalFinite

open Filter

variable {I : Type*} {V : I → WeightTest K S} {l : Filter I}

/-- Payout eligibility is only needed for finitely many payouts. -/
theorem LocalExpansion.finite_mono (h : LocalExpansion L v a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, LocalExpansion L v a b (V i) := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose J tJ hi w j e g using h
  have eg : ∀ᶠ i in l, ∀ t k,
      (Raw.of L (w t k)).obj ≠ 0 → V i (Raw.of L (w t k)).obj (j t k) := by
    simp only [eventually_all]
    exact fun t k hx => ew _ _ hx ((g t k).2 hx)
  filter_upwards [eg] with i gi
  exact ⟨hv, u, hu, fun t => ⟨J t, tJ t, hi t, w t, j t, e t,
    fun k => ⟨(g t k).1, gi t k⟩⟩⟩

theorem HasSpanBound.finite_mono {x : Obj K S} (h : HasSpanBound x a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, HasSpanBound x a b (V i) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨J, tJ, hi, c, y, e, g⟩ := h r.lay r.val rfl
  filter_upwards [eventually_all.mpr fun j => (g j).finite_mono ew] with i gi
  exact SpanBound.liquid (L:=r.lay) (v:=r.val) ⟨J, tJ, hi, c, y, e, gi⟩

end LocalFinite

section DiskExit

variable {c : ℝ} {A : Set (Obj K S)}

/-- From a sufficiently negative-mass vault we can exit with a ticket. -/
theorem LocalExpansion.exit (h : LocalExpansion L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + (b + c + bits X) < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (bits (LocalIndex K) + b) L v := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j e g using h
  let U (t) := Finset.univ.filter fun i =>
    0 ≤ j t i ∧ (Raw.of L (w t i)).obj ≠ 0
  let R (t) := (U t).image (w t)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add, rpow_bits]
    calc
      _ ≤ ∑ t, ((R t).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t : LocalIndex K, (2:ℝ)^b := by
        refine Finset.sum_le_sum fun t _ => le_trans ?_ (hi t)
        exact_mod_cast (Finset.card_image_le.trans (U t).card_le_univ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro y hy
    obtain ⟨t, _, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, hj, hne⟩ := Finset.mem_filter.mp hi
    exact hw _ _ ((g t i).2 hne) hne hj
  · intro f hf hz
    have hf' : IntegralEntries f := fun x => (hf x inferInstance).1
    have eq (t) : ∑ x, f x * v x = ∑ i, ∑ x, f x * w t i x := by
      simp_rw [e t, Finset.mul_sum]
      exact Finset.sum_comm
    have hterm (t i) :
        (∑ x, f x * w t i x = 0) ∨ LocalBound t (w t i) (u t) := by
      rcases lt_or_ge (j t i) 0 with h|h
      · right
        exact (g t i).1.mono (add_le_of_nonpos_right (by exact_mod_cast h.le))
      left
      by_cases hne : (Raw.of L (w t i)).obj = 0
      · rw [show w t i = 0 from Raw.obj_zero.mp hne]
        simp
      exact hz _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h, hne⟩)⟩)
    apply exit_zero (fun t => u t + (b+c+bits X)) _ (solid_dot hf' hv)
    · rw [tax_add, tax_const]
      linarith only [hu, hneg]
    · intro σ
      let t := some σ
      rw [eq t, map_sum]
      calc
        _ ≤ ∑ _i : I t, (2:ℝ)^(bits X) * (2^c * 2^(u t)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rcases hterm t i with h|h
          · rw [h, map_zero, norm_zero]
            positivity
          rw [map_sum]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_rpow_bits X)
            (by positivity : 0 ≤ (2:ℝ)^c * 2^(u t)))
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [map_mul, norm_mul]
          exact mul_le_mul ((hf x inferInstance).2 σ) (h.entry x) (by positivity)
            (by positivity)
        _ ≤ (2:ℝ)^b * (2^(bits X) * (2^c * 2^(u t))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hi _) (by positivity)
        _ = _ := by rw [two_add, two_add, two_add]; dsimp [t] <;> ring
    · rw [eq none]
      apply DyadicBound.sum
      intro i _
      rcases hterm none i with h|h
      · rw [h]; exact DyadicBound.zero
      refine DyadicBound.sum _ _ fun x _ =>
        ((DyadicBound.of_int (hf' x)).mul (h x)).mono ?_
      linarith only [hb, hc, bits_nonneg X]

theorem SpanBound.exit (h : SpanBound L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + b + c + 2 * bits X < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (b + (bits (LocalIndex K) + b)) L v := by
  obtain ⟨I, tI, hi, d, y, e, g⟩ := h
  choose R small inA test using
    (fun i => (g i).exit hb hc (by linarith only [hneg]) hw)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add]
    calc
      _ ≤ ∑ i, ((R i).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : I, (2:ℝ)^(bits (LocalIndex K) + b) := Finset.sum_le_sum fun i _ => small i
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hi (by positivity)
  · intro z hz
    obtain ⟨i, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact inA i z hz
  · intro f hf hz
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm _ (d i), ← Finset.mul_sum]
    rw [test i f hf _, mul_zero]
    exact fun z h => hz z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)

end DiskExit

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Powers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span bounds for restrictions of tensor powers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

variable {σ : K →+* ℂ}

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : WeightTest K S}

theorem liquid_of_tintable {a b c : ℝ}
    (h : LocalExpansion L v a b W)
    (stable : ∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tintable :
      ∀ (E : Type) [Fintype E] (f : E → X → ℂ),
        ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (2:ℝ) ^ c ∧
        ∃ (p : B → K) (d : B → X × Y → ℤ),
        (∀ y, z y = ∑ i, p i * act (d i) v y) ∧
        ∀ i, (L.prod M).Pure (d i) ∧
          ∑ e, ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2 ≤
            Fintype.card Y * ∑ e, ∑ x, ‖f e x‖ ^ 2) :
    HasSpanBound (Raw.of M z).obj (a + (bits (K →+* ℂ) + b)) (b+c) W := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j eq g using h
  let E := Σ σ : K →+* ℂ, I (some σ)
  let wt (e : E) : ℝ := u (some e.1) + j (some e.1) e.2
  let f (e : E) (x : X) : ℂ :=
    ↑((2:ℝ)^(-wt e)) * e.1 (w (some e.1) e.2 x)
  obtain ⟨B, tB, hB, p, d, ez, h⟩ := tintable E f
  let r := bits (K →+* ℂ) + b
  let extra := bits Y + r
  have he : 0 ≤ extra := add_nonneg (bits_nonneg _) (add_nonneg (bits_nonneg _) hb)
  have cost : ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ (2:ℝ) ^ r := by
    have little (e : E) : ∑ x, ‖f e x‖ ^ 2 ≤ 1 := by
      have a := (fits_scaled (σ:=e.1) (wt e) 0 (v:=w (some e.1) e.2))
      rw [zero_add, Real.rpow_zero, one_pow] at a
      exact a.mp (g _ _).1
    refine (Finset.sum_le_sum fun e _ => little e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold E r
    rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ _ => hi _
  have cost' : ↑(Fintype.card Y) * ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ ((2:ℝ)^extra)^2 := by
    calc
      _ ≤ (2:ℝ)^extra := by
        unfold extra
        rw [two_add]
        exact mul_le_mul_of_nonneg (card_le_rpow_bits Y) cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) he)
  apply SpanBound.liquid
  refine ⟨B, tB, hB.trans (two_mono (le_add_of_nonneg_left hb)), p,
    (fun i => act (d i) v), ez, fun i => ?_⟩
  refine ⟨fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra + u t), ?_, fun t => ?_⟩
  · rw [tax_add, tax_const]
    unfold extra r
    linarith only [hu]
  refine ⟨I t, tI t, (hi t).trans (two_mono (le_add_of_nonneg_right hc)),
    (fun k => act (d i) (w t k)), j t, fun y => ?_, fun k => ⟨?_, fun hn => ?_⟩⟩
  · unfold act
    simp_rw [eq t, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | none => exact (fits_act_none _ (g _ k).1).mono (le_add_of_nonneg_left he)
    | some σ =>
      rw [fits_scaled]
      simp_rw [entry_act]
      refine le_trans ?_ ((h i).2.trans cost')
      have e (x) : ↑((2:ℝ)^(-(u (some σ)+ j (some σ) k))) *
          σ (w (some σ) k x) = f ⟨σ, k⟩ x := rfl
      simp_rw [e]
      exact Finset.single_le_sum (f:=fun e =>
        ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨σ, k⟩:E))
  · have rel : Obj.Res (Raw.of L (w t k)).obj
        (Raw.of M (act (d i) (w t k))).obj :=
      Obj.res_obj.mpr ((Layout.res_iff L M _ _).mpr
        ⟨_, (h i).1.hom (Int.castRingHom K), fun _ => rfl⟩)
    exact stable _ _ _ rel ((g t k).2 (rel.ne hn)) hn

theorem liquid_power [Fintype S] [Nonempty X]
    (res : L.Res v M z) :
    ∃ d, ∀ (n : ℕ) (a b : ℝ) (W : WeightTest K S),
      0 ≤ b →
      (∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j) →
      LocalExpansion (L.pow n) (tpow v n) a b W →
      HasSpanBound ((Raw.of M z).obj ^ n)
        (a + (bits (K →+* ℂ) + b)) (b + charge d n) W := by
  obtain ⟨m, hm, hz⟩ := (Layout.res_iff _ _ _ _).mp res
  refine ⟨Fintype.card (X × Y) + Fintype.card X * Fintype.card S,
    fun n a b W hb stable h => ?_⟩
  rw [←Raw.power_obj]
  refine liquid_of_tintable (M:=M.pow n) (z:=tpow z n) h stable hb (charge_nonneg ..) ?_
  intro E tE f
  obtain ⟨B, tB, hB, p, d, e, pure⟩ := benign_power hm n f
  refine ⟨B, tB, by rw [two_charge]; exact_mod_cast hB, p, d, fun y => ?_, pure⟩
  rw [tpow_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold act
  simp_rw [Finset.mul_sum, tpow_apply]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-! ### Bonds and their liquidity -/

universe u

/-- Prices on the working site set, with slopes. -/
structure WeightedPrices (K S : Type) [Field K] (I : Type u) where
  price : I → Price K S
  slope : I → ℝ
  nonneg : ∀ i, 0 ≤ slope i

variable {I : Type u}

/-- Price cut: allowable given a bill at each price. -/
def WeightedPrices.within (P : WeightedPrices K S I) (b : I → ℝ) : WeightTest K S :=
  fun x j => ∀ i, P.price i x + P.slope i * j ≤ b i

/-- A bond: if nonzero, comes by restriction from a tensor with vaults
for its powers, at mass per copy `a`, logarithmic overhead and bill
per copy `b`. -/
def PowerBound (P : WeightedPrices K S I) (x : Obj K S) (a : ℝ) (b : I → ℝ) : Prop :=
  x ≠ 0 →
  ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (v : X → K),
    Obj.Res (Raw.of L v).obj x ∧
    ∃ d, ∀ n : ℕ, LocalExpansion (L.pow n) (tpow v n) (n*a) (charge d n)
      (P.within (fun i => n * b i))

namespace PowerBound

variable {P : WeightedPrices K S I} {x y : Obj K S} {a a' : ℝ} {b b' : I → ℝ}

lemma mono (h : PowerBound P x a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    PowerBound P x a' b' := by
  intro hx
  obtain ⟨X, tX, L, v, rel, d, g⟩ := h hx
  exact ⟨X, tX, L, v, rel, d, fun n => (g n).mono
    (by gcongr) le_rfl (fun _ _ h i => (h i).trans
      (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)))⟩

lemma res (h : PowerBound P x a b) (rel : x.Res y) :
    PowerBound P y a b := by
  intro hy
  obtain ⟨X, tX, L, v, r, g⟩ := h (rel.ne hy)
  exact ⟨X, tX, L, v, r.trans rel, g⟩

theorem via_obj {α β}
    (eq : (Raw.of L v).obj = (Raw.of M z).obj)
    (ne : (Raw.of L v).obj ≠ 0)
    (h : LocalExpansion M z α β W) : LocalExpansion L v α β W := by
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  rw [show v = z ∘ e from funext eq]
  exact h.comap e he

lemma mul (hx : PowerBound P x a b) (hy : PowerBound P y a' b') :
    PowerBound P (x*y) (a+a') (fun i => b i + b' i) := by
  intro hn
  obtain ⟨X, tX, L, v, r, c, g⟩ := hx (left_ne_zero_of_mul hn)
  obtain ⟨Y, tY, M, z, s, d, h⟩ := hy (right_ne_zero_of_mul hn)
  refine ⟨X × Y, inferInstance, L.prod M, tmul v z, r.mul s, c+d, fun n => ?_⟩
  rw [charge_add, mul_add]
  refine via_obj ?_ ?_ ((g n).prod (h n) ?_)
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj =
      ((Raw.of L v).power n).obj * ((Raw.of M z).power n).obj
    rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj ≠ 0
    rw [Raw.power_obj, Raw.prod_obj]
    exact pow_ne_zero _ ((r.mul s).ne hn)
  · intro x j y k hx hy _ i
    rw [Int.cast_add]
    linarith only [hx i, hy i, (P.price i).mul_le x y]

lemma of_fits (hv : IntegralEntries v) (g : ∀ t, LocalBound t v a) :
    PowerBound P (Raw.of L v).obj a (fun i => P.price i (Raw.of L v).obj) := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, 0, fun n => ?_⟩
  rw [charge, Nat.cast_zero, zero_mul]
  refine LocalExpansion.trivial (hv.pow _) (fun t => (g t).pow _) ?_
  intro i
  rw [Int.cast_zero, mul_zero, add_zero]
  change P.price i ((Raw.of L v).power n).obj ≤ _
  rw [Raw.power_obj, (P.price i).pow]

lemma one : PowerBound P (1 : Obj K S) 0 (fun _ => 0) := by
  refine (of_fits (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
    (fun _ => isIntegral_one) (fun _ => LocalBound.unit _)).mono le_rfl fun i => ?_
  exact (P.price i).one.le

lemma prod {J : Type*} (t : Finset J) (x : J → Obj K S) (a : J → ℝ) (b : J → I → ℝ)
    (h : ∀ j ∈ t, PowerBound P (x j) (a j) (b j)) :
    PowerBound P (∏ j ∈ t, x j) (∑ j ∈ t, a j) (fun i => ∑ j ∈ t, b j i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (one (P:=P))
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul
      (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

/-- Crude bound on a fixed object after arbitrary site relabeling. -/
theorem crude (x : Obj K S) :
    ∃ a, ∀ {T : Type} {J : Type u} (P : WeightedPrices K T J) (f : S → T),
      PowerBound P (Obj.map f x) a (fun i => P.price i (Obj.map f x)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := h.fits
  refine ⟨a, fun {T J} P f => ?_⟩
  let L := r.lay.map f
  let x := (Raw.of L r.val).obj
  let y := (Raw.of L (z • r.val)).obj
  have rel : x.Res y := by
    apply Obj.res_obj.mpr
    rw [show z • r.val = (fun i => r.val i * z) from funext fun _ => mul_comm ..]
    exact Layout.res_mul _ (L.pure_const _)
  have inv : y.Res x := by
    apply Obj.res_obj.mpr
    change L.Res (z • r.val) L r.val
    have eq : (fun i => (z • r.val) i * z⁻¹) = r.val := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hz, one_mul]
    simpa only [eq] using Layout.res_mul (z • r.val) (L.pure_const z⁻¹)
  exact (((of_fits (L:=L) h ha).res inv).mono le_rfl fun i => (P.price i).res rel)

theorem liquidity_core [Fintype S] (h : PowerBound P x a b) (hx : x ≠ 0) :
    ∃ d, ∀ n : ℕ,
      let e := bits (K →+* ℂ) + charge d n
      HasSpanBound (x^n) (n*a + e) e (P.within (fun i => n * b i)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨X, tX, L, v, rel, c, g⟩ := h hx
  have : Nonempty X := ⟨(Raw.exists_ne (rel.ne hx)).choose⟩
  obtain ⟨d, p⟩ := liquid_power (Obj.res_obj.mp rel)
  refine ⟨c+d, fun n => ?_⟩
  dsimp only
  rw [charge_add]
  have transfer : ∀ r s j, Obj.Res r s → P.within (fun i => n * b i) r j →
      s ≠ 0 → P.within (fun i => n * b i) s j :=
    fun _ _ _ rs hr _ i => (add_le_add_left ((P.price i).res rs) _).trans (hr i)
  refine (p n _ _ _ (charge_nonneg ..) transfer (g n)).mono
    ?_ (le_add_of_nonneg_left (bits_nonneg _)) (fun _ _ => id)
  linarith only [charge_nonneg d n]

lemma liquid [Finite S] (h : PowerBound P x a b) :
    ∃ e, HasSpanBound x (a+e) e (P.within b) := by
  by_cases hx : x = 0
  · rw [hx]
    exact ⟨0, HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  exact ⟨bits (K →+* ℂ) + charge d 1, by simpa using g 1⟩

open Filter in
lemma liquid_pow [Finite S] (h : PowerBound P x a b) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      HasSpanBound (x^n) (n*a + ε*n) (ε*n) (P.within (fun i => n * b i)) := by
  by_cases hx : x = 0
  · exact ⟨1, by decide, by rw [hx, pow_one]; exact HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (bits (K →+* ℂ) / (ε/2)))
  obtain ⟨n, np, hn, cn⟩ := ((eventually_gt_atTop 0).and
    (big.and (eventually_charge_le d (half_pos he)))).exists
  have le : bits (K →+* ℂ) + charge d n ≤ ε*n := by
    linarith only [(div_le_iff₀ (half_pos he)).mp hn, cn]
  exact ⟨n, np, (g n).mono (by gcongr) le (fun _ _ => id)⟩

end PowerBound

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Weights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping words and restricting to nonnegative weights
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative

set_option maxHeartbeats 50000

abbrev GradedTensor (K S : Type) [Field K] :=
  (Multiplicative ℕ × Obj K S) × Multiplicative ℤ

variable {K S : Type} [Field K] {I : Type*}

abbrev issue (n : ℕ) (x : Obj K S) (j : ℤ) : GradedTensor K S :=
  ((ofAdd n, x), ofAdd j)

/-- Tokens meeting the price cut; only unit object at zero length. -/
def WeightedPrices.bank (P : WeightedPrices K S I) (b : I → ℝ) : Submonoid (GradedTensor K S) where
  carrier := {t | P.within (fun i => toAdd t.1.1 * b i) t.1.2 (toAdd t.2) ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨fun i => ?_, fun _ => rfl⟩
    change P.price i 1 + _ ≤ _
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, k⟩ ⟨h, hx⟩ ⟨g, hy⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, Nat.cast_add]
      linarith only [h i, g i, (P.price i).mul_le x y]
    · change toAdd (n*m) = 0 → x * y = 1
      rw [toAdd_mul]
      intro e
      rcases Nat.add_eq_zero_iff.mp e with ⟨a, b⟩
      exact (congrArg₂ (· * ·) (hx a) (hy b)).trans (one_mul _)

/-- Payouts from an inventory, at a given length. -/
def issues (M : Submonoid (GradedTensor K S)) (n : ℕ) : WeightTest K S :=
  fun x j => issue n x j ∈ M

variable [NumberField K]

def reserve (P : WeightedPrices K S I) (b : I → ℝ)
    (s : Set (GradedTensor K S)) : Submonoid (GradedTensor K S) :=
  Submonoid.closure (s ∩ P.bank b)

def Cashable (P : WeightedPrices K S I) (b : I → ℝ) (a δ : ℝ)
    (t : Multiplicative ℕ × Obj K S) (s : Set (GradedTensor K S)) (c : ℝ) : Prop :=
  let n := toAdd t.1
  HasSpanBound t.2 (n*a + (n*δ+c)) (n*δ+c) (issues (reserve P b s) n)

lemma batch (P : WeightedPrices K S I) (b : I → ℝ) (a δ : ℝ) :
    Batch (Cashable P b a δ) where
  mono h hs le := by
    unfold Cashable at *
    exact h.mono (by gcongr) (by gcongr)
      (fun _ _ hx => Submonoid.closure_mono (Set.inter_subset_inter_left _ hs) hx)
  one := by
    simp only [Cashable, Prod.snd_one, Prod.fst_one, toAdd_one, Nat.cast_zero,
      zero_mul, add_zero]
    exact HasSpanBound.one (Submonoid.one_mem _)
  mul hx hy := by
    simp only [Cashable, Prod.snd_mul, Prod.fst_mul, toAdd_mul, Nat.cast_add,
      add_mul] at *
    rw [add_add_add_comm (_*δ), add_add_add_comm (_*a)]
    exact hx.mul hy (fun _ _ _ _ hr hs _ => Submonoid.mul_mem _ hr hs)

variable {P : WeightedPrices K S I} {b : I → ℝ} {a δ : ℝ}

lemma cash {n : ℕ} {x : Obj K S} {e c : ℝ}
    (hn : 0 < n)
    (h : HasSpanBound x (n*a + e) e (P.within (fun i => n * b i)))
    (le : e ≤ n*δ + c) :
    ∃ s, s.Finite ∧ Cashable P b a δ (ofAdd n, x) s c := by
  have key : ∀ᶠ s : Finset (GradedTensor K S) in atTop,
      HasSpanBound x (n*a + e) e (issues (reserve P b s) n) := by
    apply h.finite_mono
    intro y j _ hy
    filter_upwards [eventually_finset_mem_atTop (issue n y j)] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, fun z => (hn.ne' z).elim⟩
  obtain ⟨s, hs⟩ := key.exists
  exact ⟨s, s.finite_toSet, hs.mono (add_le_add_right le _) le (fun _ _ => id)⟩

/-- Uniform inventory funding words at the stated liquidity, up to
a per-unit charge δ and a constant charge. -/
theorem stock [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) (fun i => n * b i))
    (hd : 0 < δ) :
    ∃ M : Submonoid (GradedTensor K S), M.FG ∧ M ≤ P.bank b ∧
      ∃ c : ℝ, ∀ n, ∀ x ∈ Words A n,
        HasSpanBound x (n*a + (n*δ+c)) (n*δ+c) (issues M n) := by
  refine (fun H => ?_) ((batch P b a δ).uniformly
    (Alpha.generators_finite hf) ?_ ?_)
  · obtain ⟨s, fs, c, g⟩ := H
    refine ⟨reserve P b s, ?_,
      Submonoid.closure_le.mpr Set.inter_subset_right,
      c, fun n x hx => g (ofAdd n, x) (words_iff.mp hx)⟩
    have f := fs.inter_of_left (P.bank b)
    exact ⟨f.toFinset, by rw [f.coe_toFinset]; rfl⟩
  · rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
    obtain ⟨c, h⟩ := (hb n x hx).liquid
    obtain ⟨s, fs, g⟩ := cash (δ:=δ) (c:=c) hn h
      (le_add_of_nonneg_left (by positivity))
    exact ⟨s, fs, c, g⟩
  · rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
    change 0 < n at hn
    obtain ⟨m, hm, h⟩ := (hb n x hx).liquid_pow
      (by positivity : (0:ℝ) < n*δ)
    simp only [← mul_assoc (m:ℝ), ← Nat.cast_mul] at h
    obtain ⟨s, fs, g⟩ := cash (δ:=δ) (c:=0) (Nat.mul_pos hm hn) h
      (by rw [Nat.cast_mul, add_zero]; exact le_of_eq (by ring))
    refine ⟨s, fs, m, hm, ?_⟩
    have eq : (ofAdd n, x)^m = (ofAdd (m*n), x^m) :=
      Prod.ext (ofAdd_nsmul m n).symm rfl
    rw [eq]
    exact g

omit [NumberField K] in
/-- Nonnegative-weight payouts from the stock have a uniform finite
alphabet at the target prices. -/
theorem withdraw {M : Submonoid (GradedTensor K S)}
    (fg : M.FG) (ok : M ≤ P.bank b) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ n x j, issues M n x j → 0 ≤ j → x ∈ Words B n := by
  let w : GradedTensor K S →* _ := MonoidHom.snd _ _
  obtain ⟨s, hs⟩ := fg_cut w fg
  let B : Alpha K S := (fun t => (toAdd t.1.1, t.1.2)) '' (s : Set (GradedTensor K S))
  have good (t) (ht : t ∈ (s : Set (GradedTensor K S))) :
      t ∈ P.bank b ∧ 0 ≤ toAdd t.2 := by
    have h : t ∈ cut w M := by rw [← hs]; exact Submonoid.subset_closure ht
    exact ⟨ok h.1, h.2⟩
  refine ⟨B, s.finite_toSet.image _, ?_, ?_⟩
  · rintro n x ⟨t, ht, e⟩ i
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨⟨h, _⟩, pos⟩ := good t ht
    refine le_trans ?_ (h i)
    exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _) (by exact_mod_cast pos))
  · have all (t) (ht : t ∈ cut w M) : t.1.2 ∈ Words B (toAdd t.1.1) := by
      rw [← hs] at ht
      induction ht using Submonoid.closure_induction with
      | mem t ht =>
        rcases Nat.eq_zero_or_pos (toAdd t.1.1) with hz | hp
        · rw [(good t ht).1.2 hz, hz]; exact word_one
        · exact word_single ⟨t, ht, rfl⟩ hp
      | one => exact word_one
      | mul _ _ _ _ h k => exact word_mul h k
    exact fun n x j h hj => all (issue n x j) ⟨h,hj⟩

/-- Cash a funded ticket using a single finite alphabet (uniform as
power varies), with small overhead rate. -/
theorem redeem [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) (fun i => n * b i))
    (r : Raw K S) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (room : a + ε/2 + c + 2 * bits r.X ≤ 0) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A n) (c*n) (ε/2*n) (r.obj ^ n) →
        DualBound (Words B n) (c*n) (ε*n) (r.obj ^ n) := by
  have hd : 0 < ε/8 := by positivity
  obtain ⟨M, fg, ok, d, stock⟩ := stock hf hb hd
  obtain ⟨B, fb, cheap, bank⟩ := withdraw fg ok
  refine ⟨B, fb, cheap, ?_⟩
  have large (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n*(ε/8) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_gt_atTop _)
  filter_upwards [large (-d), large (d + bits (LocalIndex K))] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket (L := r.lay.pow n) (t := tpow r.val n)
  rw [show ε*n = ε/2*n + ε/2*n by ring]
  refine (t _ _ _ rfl).trans (fun w hw => ?_)
  have g := stock n _ hw (r.lay.pow n) w rfl
  refine (g.exit (by linarith only [h1])
    (mul_nonneg hc.le (Nat.cast_nonneg n)) ?_
    (fun y j hy _ hj => bank n y j hy hj)).mono
    Set.Subset.rfl le_rfl ?_
  · rw [bits_fun, Nat.card_fin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room,
      h2, bits_nonneg (LocalIndex K)]
  · linarith only [h2, bits_nonneg (LocalIndex K)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_UniformBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform bounds for powers of a family of tensors
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S T : Type} [Field K] [NumberField K] {I : Type*}

open Filter
open scoped Pointwise

/-- Bonds uniformly across a menu. -/
def UniformBound (P : WeightedPrices K S I) (U : Set (Obj K S)) (a : ℝ) (b : I → ℝ) : Prop :=
  ∀ x ∈ U, PowerBound P x a b

namespace UniformBound

variable {P : WeightedPrices K S I} {U V : Set (Obj K S)}
variable {a a' : ℝ} {b b' : I → ℝ}

lemma singleton {x : Obj K S} (h : PowerBound P x a b) : UniformBound P {x} a b := by
  rintro _ rfl
  exact h

lemma mono (h : UniformBound P U a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    UniformBound P U a' b' :=
  fun _ hx => (h _ hx).mono ha hb

lemma mul (h : UniformBound P U a b) (k : UniformBound P V a' b') :
    UniformBound P (U*V) (a+a') (fun i => b i + b' i) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (h _ hx).mul (k _ hy)

lemma pow (h : UniformBound P U a b) (n : ℕ) :
    UniformBound P (U^n) (n*a) (fun i => n * b i) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact singleton PowerBound.one
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma pad {x : Obj K S} {J : ℕ}
    (hj : 0 < J) (h : UniformBound P U (J*a) (fun i => J * b i))
    (buy : AsymptoticSpan (x^J) U) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Alpha K S, A.Finite ∧
      (∀ n y, (n,y) ∈ A → PowerBound P y (n*a) (fun i => n * b i)) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A (J*n)) (c*(J*n : ℕ)) (ε*(J*n : ℕ)) (x^(J*n)) := by
  obtain ⟨B, fb, hb, yes⟩ := buy (c*J) (ε*J) (by positivity)
  refine ⟨TensorPrice.pad J B, fb.image _, ?_, yes.mono ?_⟩
  · rintro n y ⟨⟨m,z⟩, hz, e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨w, hw, rel⟩ := hb hz
    simp only [Nat.mul_comm J, Nat.cast_mul, mul_assoc]
    exact (h.pow m w hw).res rel
  · intro n t
    rw [pow_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
    exact t.mono (words_pad hj) le_rfl le_rfl

end UniformBound

/-- ThermalSystem principle. It suffices to finance a purchase with
sufficiently negative mass per unit. In that financing we may
add hidden sites and choose extensions and slopes.

We ask that all powers of the requested menu be finite; this is
automatic if the menu is finite. -/
theorem engine [Laws] [Finite S] [Nonempty S]
    (x : Obj K S) (V : Set (Obj K S)) (b : Price K S → ℝ)
    (live : Live V) (finite : ∀ n : ℕ, (V^n).Finite)
    (budget : ∀ i, ∃ y ∈ V, b i ≤ i y)
    (finance : ∀ a : ℝ,
      ∃ (J : ℕ) (_ : 0 < J),
      ∃ (T : Type) (_ : Finite T) (f : S → T) (_ : Function.Injective f),
      ∃ (P : WeightedPrices K T (Price K S)) (_ : ∀ i, (P.price i).pull f = i),
      ∃ (U : Set (Obj K T)), UniformBound P U (J*a) (fun i => J * b i) ∧
        AsymptoticSpan ((Obj.map f x)^J) U) :
    AsymptoticSpan x V := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  apply Laws.splice _ _ live
  intro c hc ε he
  let a := -(ε/2 + c + 2 * bits r.X)
  obtain ⟨J, hj, T, _, f, hf, P, ext, U, fund, buy⟩ := finance a
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  obtain ⟨A, fa, hb, tickets⟩ := UniformBound.pad hj fund buy c (half_pos he)
  have room : a + ε/2 + c + 2 * bits r.X ≤ 0 := by unfold a; linarith only
  obtain ⟨B, fb, cheap, upgrade⟩ := redeem fa hb (r.map f) hc he room
  refine ⟨J, hj, B.pre f, Alpha.finite_pre fb hg, fun m y hy _ => ?_, ?_⟩
  · refine buy_of_prices _ _ (finite m) (live.pow m) (fun i => ?_)
    obtain ⟨z, hz, low⟩ := budget i
    have hi : i y ≤ m * b i :=
      (congrArg (fun q : Price K S => q y) (ext i)).symm.trans_le
        (cheap m (Obj.map f y) hy i)
    exact ⟨z^m, Set.pow_mem_pow hz, hi.trans (by rw [i.pow]; gcongr)⟩
  · have tend : Tendsto (J * ·) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hj) tendsto_id
    filter_upwards [tickets, tend.eventually upgrade] with n t u
    apply DualBound.word_unmap hg
    rw [map_pow]
    exact u t

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Asymptotic order from price comparisons after arbitrary site maps
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Pointwise Classical

set_option maxHeartbeats 50000

variable {K S : Type} [Field K] [NumberField K]

/-- Finance a lower target via an upper budget at arbitrarily
negative mass, via an extended menu. -/
def PriceComparison (lo hi : Price K S → ℝ) : Prop :=
  ∀ a : ℝ,
    ∃ (J : ℕ) (_ : 0 < J),
    ∃ (T : Type) (_ : Finite T) (i : S → T) (_ : Function.Injective i),
    ∃ (P : WeightedPrices K T (Price K S)) (_ : ∀ p, (P.price p).pull i = p),
    ∃ U : Menu K T, UniformBound P U (J*a) (fun p => J * hi p) ∧
      ∀ q : Price K T, J * lo (q.pull i) ≤ q.pay U

def Finance (D Y : Menu K S) : Prop :=
  PriceComparison (fun p => p.pay D) (fun p => p.pay Y)

universe u

/-- Crude finance of a menu, with no discount. -/
theorem crude (d : Menu K S) :
    ∃ a, ∀ {T} {I : Type u} (P : WeightedPrices K T I) (i : S → T),
      UniformBound P (Menu.map i d) a (fun p => ((P.price p).pull i).pay d) := by
  choose mass h using fun x : d => PowerBound.crude.{u} x.val
  obtain ⟨y, hy⟩ := Finite.exists_max mass
  refine ⟨mass y, fun P i => ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (h ⟨x,hx⟩ P i).mono (hy _) (fun p => ((P.price p).pull i).le_pay hx)

namespace Finance

variable {D Y : Menu K S}

lemma pow (h : Finance D Y) {n : ℕ} (hn : 0 < n) :
    Finance (D^n) (Y^n) := by
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a/n)
  refine ⟨J, hj, T, ft, i, hi, P, ext, U^n, (fund.pow n).mono ?_ ?_, fun q => ?_⟩
  · rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  · intro p
    dsimp only
    rw [mul_left_comm, p.pay_pow]
  · dsimp only
    rw [Price.pay_pow, q.pay_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low q) (Nat.cast_nonneg _)

lemma credit (s : Menu K S)
    (h : PriceComparison (fun p => p.pay D - p.pay s) (fun p => p.pay Y - p.pay s)) :
    Finance D Y := by
  obtain ⟨b, crude⟩ := crude.{1} s
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a-b)
  refine ⟨J, hj, T, ft, i, hi, P, ext, (Menu.map i s)^J * U,
    (((crude P i).pow J).mul fund).mono (by linarith only) ?_, fun q => ?_⟩
  · intro p
    rw [ext]
    linarith only
  · rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
    linarith only [low q]

lemma spectator (h : Finance D Y) (s : Menu K S) :
    Finance (s*D) (s*Y) := by
  apply credit s
  simpa only [Finance, Price.pay_mul, add_sub_cancel_left] using h

variable [Laws]

lemma buy [Finite S] [Nonempty S] (h : Finance D Y)
    {x z : Obj K S} (hx : x ∈ D) (rel : x.Res z) :
    AsymptoticSpan z Y := by
  apply engine z Y (fun p => p.pay Y) Y.live (Menu.finite_pow Y.finite)
  · intro p
    obtain ⟨y, hy, _, eq⟩ := p.pay_achieve Y
    exact ⟨y, hy, eq.le⟩
  · intro a
    obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h a
    have : Nonempty T := Nonempty.map i inferInstance
    refine ⟨J, hj, T, ft, i, hi, P, ext, U, fund,
      buy_of_prices _ _ U.finite U.live (fun q => ?_)⟩
    obtain ⟨y, hy, _, eq⟩ := q.pay_achieve U
    refine ⟨y, hy, le_trans ?_ ((low q).trans eq.le)⟩
    rw [q.pow, ← q.pull_apply]
    exact mul_le_mul_of_nonneg_left (((q.pull i).res rel).trans
      ((q.pull i).le_pay hx)) (Nat.cast_nonneg _)

lemma tx (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T),
    Finance (Menu.map f D) (Menu.map f Y)) :
    AsymptoticOrder (D : Set (Obj K S)) Y := by
  intro T ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [pow_zero] at hx ⊢
    exact AsymptoticSpan.res ⟨_, Set.mul_mem_mul (Set.mem_singleton _) hx, rel⟩
  by_cases hz : z = 0
  · rw [hz]
    exact AsymptoticSpan.zero _
  have hs := left_ne_zero_of_mul (rel.ne hz)
  exact (((h f).pow pos).spectator (Menu.single s hs)).buy
    (Menu.mul_mem (Menu.mem_single hs |>.mpr rfl) hx) rel

end Finance

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Expansion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tile expansion

A bond criterion by splitting per column with two weights.
Products give an expansion indexed by words for each power; we
compress by their histograms, as in `Tensor/Price/Sums` (compare
also `splitPower` usage in `Tensor/Flat/Laws`).
Price width and one bit of column bound per factor pay for the
summation along each fiber; weights are consistent by histogram.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]

variable {t : LocalIndex K}

/-- Price bound, required only on nonzero tensors. -/
def AtMost (p : Price K S) (x : Obj K S) (b : ℝ) : Prop :=
  x ≠ 0 → p x ≤ b

variable {p : Price K S} {x : Obj K S} {b b' : ℝ}
  {I : Type} [Finite I] {L : Layout S X} {g : I → S}

lemma AtMost.mono (h : AtMost p x b) (le : b ≤ b') : AtMost p x b' :=
  fun hx => (h hx).trans le

lemma AtMost.prod {x : Y → Obj K S} {b : Y → ℝ} (h : ∀ i, AtMost p (x i) (b i)) :
    AtMost p (∏ i, x i) (∑ i, b i) := by
  intro hn
  exact (p.prod_le _ _).trans
    (Finset.sum_le_sum fun i hi => h i (Finset.prod_ne_zero_iff.mp hn i hi))

lemma AtMost.pi {n : ℕ} {v : Fin n → X → K} {b : Fin n → ℝ}
    (h : ∀ i, AtMost p (Raw.of L (v i)).obj (b i)) :
    AtMost p (Raw.of (L.pow n) (tpi v)).obj (∑ i, b i) := by
  change AtMost p (Raw.pi (fun i => Raw.of L (v i))).obj _
  rw [Raw.pi_obj]
  exact prod h

variable [Laws]

lemma AtMost.sum (hg : L.supp ⊆ Set.range g)
    {v : Y → X → K} (h : ∀ i, AtMost p (Raw.of L (v i)).obj b) :
    AtMost p (Raw.of L (∑ i, v i)).obj (b + p.width g * bits Y) := by
  intro hn
  obtain ⟨i, hi⟩ : ∃ i, (Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    exact hn (Raw.obj_zero.mpr (Finset.sum_eq_zero fun i _ => Raw.obj_zero.mp (he i)))
  have : Nonempty Y := ⟨i⟩
  obtain ⟨j, hj⟩ := Laws.summation p L v g hg
  refine hj.trans (add_le_add_left ?_ _)
  by_cases e : (Raw.of L (v j)).obj = 0
  · rw [e, p.zero]
    exact (p.nonneg _).trans (h i hi)
  · exact h j e

omit [Laws] in
lemma tally [DecidableEq Y] {n : ℕ} (f : Fin n → Y) (j : Y → ℤ) :
    ∑ i, j (f i) = ∑ y, ((wordType f y).val : ℤ) * j y := by
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [wordType]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => congrArg j i.property

omit [Laws] in
lemma fiber_le {n : ℕ} (a : Bool → Fin (n+1)) :
    bits {f // wordType f = a} ≤ n := by
  rcases isEmpty_or_nonempty {f // wordType f = a} with he | ⟨⟨f, rfl⟩⟩
  · simp [bits]
  · simpa using bits_wordType_fiber f (fun _ => 1)
      (by rw [Fintype.sum_bool, Real.rpow_neg_one]; norm_num)

/-- Criterion for getting a bond from binary splittings. The hypothesis
budgets for one bit of summation (width on the pricing side, one on the
size side) per copy. -/
theorem PowerBound.binary [NumberField K]
    {D : Type*} {P : WeightedPrices K S D} {v : X → K} {u : LocalIndex K → ℝ}
    {a : ℝ} {b : D → ℝ}
    (hv : IntegralEntries v) (hg : L.supp ⊆ Set.range g) (hu : tax u ≤ a)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        ∀ k, AtMost (P.price k) (Raw.of L (w i)).obj
          (b k - (P.price k).width g - P.slope k * j i)) :
    PowerBound P (Raw.of L v).obj a b := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, Fintype.card Bool, fun n =>
    ⟨hv.pow n, (fun t => n * u t), by rw [tax_scale]; gcongr, fun t => ?_⟩⟩
  obtain ⟨w, j, eq, e⟩ := split t
  let T := Bool → Fin (n+1)
  let wt (r : T) : ℤ := ∑ i, ((r i).val : ℤ) * j i
  let word (f : Fin n → Bool) := tpi (fun i => w (f i))
  refine ⟨T, inferInstance, by rw [two_charge]; simp [T],
    (fun r => ∑ f : {f // wordType f = r}, word f.val), wt, fun x => ?_, fun r => ?_⟩
  · simp only [tpow_apply, eq, Finset.sum_apply]
    exact (Fintype.prod_sum (fun i k => w k (x i))).trans
      (Fintype.sum_fiberwise wordType (fun f => word f x)).symm
  let F := {f // wordType f = r}
  have wt_eq (f : F) : ∑ i, (j (f.val i) : ℝ) = (wt r : ℝ) := by
    rw [← Int.cast_sum, tally, f.property]
  have low : bits F ≤ _ := fiber_le r
  constructor
  · have each (f : F) : LocalBound t (word f.val) (n * (u t - 1) + wt r) := by
      simpa only [Finset.sum_add_distrib, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using LocalBound.pi (fun i => (e (f.val i)).1)
    exact (LocalBound.sum each).mono (by linarith only [low])
  · intro hn k
    have each (f : F) : AtMost (P.price k) (Raw.of (L.pow n) (word f.val)).obj
        (n * (b k - (P.price k).width g) - P.slope k * wt r) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub] using AtMost.pi (fun i => (e (f.val i)).2 k)
    have est := AtMost.sum ((L.supp_pow n).trans hg) each hn
    linarith only [est, mul_le_mul_of_nonneg_left low ((P.price k).width_nonneg g)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Defect
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pull _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_scale _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price defects from local approximations
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

/-- One tile paying a discounted bill. -/
structure PriceDefect (p : Price K S) where
  tile : Obj K S
  live : tile ≠ 0
  tests : Finset (Obj K S)
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T : Type} {I : Type 1}
      (f : S → T) (P : WeightedPrices K T I) (scale err : I → ℝ) :
    (∀ i, 0 ≤ scale i) →
    (∀ i, P.slope i = scale i * slope) →
    (∀ i, ∀ x ∈ tests, P.price i (Obj.map f x) ≤ scale i * p x + err i) →
    PowerBound P (Obj.map f tile) (-1)
      (fun i => scale i * (p tile - 20) + 2 * err i)

variable [Laws] [Finite S] {p : Price K S} {L : Layout S X} {v : X → K}

lemma discount_binary (hn : (Raw.of L v).obj ≠ 0)
    (hv : IntegralEntries v) {u : LocalIndex K → ℝ} (hu : tax u ≤ -1)
    {r : ℝ} (hr : 0 ≤ r)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        AtMost p (Raw.of L (w i)).obj
          (p (Raw.of L v).obj - 20 - p.width id - r * j i)) :
    Nonempty (PriceDefect p) := by
  choose w j eq h using split
  let bit : Obj K S := (Raw.label K id (Fin 2)).obj
  let F := fun a : LocalIndex K × Bool => (Raw.of L (w a.1 a.2)).obj
  refine ⟨⟨_, hn, insert bit (Finset.univ.image F), _, hr, ?_⟩⟩
  intro T I f P scale err nn sl low
  have supp : (L.map f).supp ⊆ Set.range f := by
    rw [Layout.supp_map]
    exact Set.image_subset_range _ _
  refine PowerBound.binary hv supp hu (fun t => ⟨w t, j t, eq t, fun i =>
    ⟨(h t i).1, fun k live => ?_⟩⟩)
  have width : (P.price k).width f ≤ scale k * p.width id + err k := by
    refine ((P.price k).width_pull f id).symm.le.trans ?_
    exact low k bit (Finset.mem_insert_self ..)
  let x := (Raw.of L (w t i)).obj
  change Obj.map f x ≠ 0 at live
  have lx : x ≠ 0 := fun e => live (by rw [e, map_zero])
  apply (low k x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(t,i), Finset.mem_univ _, rfl⟩))).trans
  rw [sl]
  linarith only [width, mul_le_mul_of_nonneg_left ((h t i).2 lx) (nn k)]

omit [NumberField K] in
lemma cost_other (e : X → K)
    (h : AtMost p (Raw.of L (v-e)).obj (p (Raw.of L v).obj)) :
    p (Raw.of L e).obj ≤ p (Raw.of L v).obj + p.width id := by
  have rel : Obj.Res (Raw.of L (v-e)).obj (Raw.of L (-(v-e))).obj := by
    apply Obj.res_obj.mpr
    rw [show -(v-e) = (fun i => (v-e) i * (-1)) from
      funext fun _ => (mul_neg_one _).symm]
    exact Layout.res_mul _ (L.pure_const _)
  calc
    _ = p (Raw.of L (v + -(v-e))).obj := by rw [← sub_eq_add_neg, sub_sub_cancel]
    _ ≤ _ := by
      refine (p.add_le L _ _ id (by simp)).trans
        (add_le_add_left (max_le le_rfl ((p.res rel).trans ?_)) _)
      by_cases n : (Raw.of L (v-e)).obj = 0
      · rw [n, p.zero]; exact p.nonneg _
      · exact h n

open Filter

/-- Height obstruction on a finite site set. -/
def FiniteObstruction (K S : Type) [Field K] [NumberField K] (p : Price K S) : Prop :=
  ∀ {X} [Fintype X] (L : Layout S X) (v : X → K),
    v ≠ 0 → IntegralEntries v →
    ∀ (a : LocalIndex K → ℝ), tax a < 0 → ∀ δ : ℝ, 0 < δ →
      ¬ ∀ᶠ n : ℕ in atTop, ∀ t, ∃ e, LocalBound t e (n * a t) ∧
        AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
          (n * (p (Raw.of L v).obj - δ))

omit [Laws] in
lemma eventually_large {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ n * c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (a / c))] with _ hn
  exact (div_le_iff₀ hc).mp hn

omit [Laws] in
theorem fits_shift (hv : IntegralEntries v) (a : LocalIndex K → ℝ) :
    ∃ C : ℕ, (0:ℝ) < C ∧ ∀ t, LocalBound t v (a t + C) := by
  obtain ⟨b, hb⟩ := hv.fits
  obtain ⟨m, hm⟩ := (Set.finite_range (fun t => b - a t)).bddAbove
  obtain ⟨C, hc⟩ := exists_nat_gt (max m 0)
  exact ⟨C, (le_max_right ..).trans_lt hc, fun t => (hb t).mono
    (by have h : b - a t ≤ m := hm ⟨t,rfl⟩
        linarith only [h, (le_max_left ..).trans hc.le])⟩

/-- If a discount tile is impossible, the height obstruction holds. -/
theorem fence_of_no_discount (ng : PriceDefect p → False) : FiniteObstruction K S p := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨C, hc, fit⟩ := fits_shift hv a
  let r := δ/2 / C
  have hr : 0 < r := div_pos (half_pos hd) hc
  have rC : r * C = δ / 2 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨M, hM⟩ := (eventually_large hr (20 + 2 * p.width id)).exists
  obtain ⟨n, choose, taxroom, room⟩ := (fail.and
    ((eventually_large (neg_pos.mpr ha) (M+3)).and
    (eventually_large (half_pos hd) (20 + p.width id)))).exists
  have block : (Raw.of (L.pow n) (tpow v n)).obj = (Raw.of L v).obj ^ n :=
    (Raw.of L v).power_obj n
  have live : (Raw.of (L.pow n) (tpow v n)).obj ≠ 0 :=
    block.symm ▸ pow_ne_zero n (mt Raw.obj_zero.mp hn)
  let u := fun t => n * a t + ((M:ℝ)+2)
  have hu : tax u ≤ -1 := by
    rw [tax_add, tax_const, tax_scale]
    linarith only [taxroom]
  apply ng
  apply Classical.choice
  refine discount_binary live (hv.pow n) hu hr.le ?_
  intro t
  obtain ⟨e, he, low⟩ := choose t
  refine ⟨(fun i => if i then tpow v n - e else e),
    (fun i => if i then n*C else -(M:ℤ)),
    by simp, ?_⟩
  intro i
  cases i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    refine ⟨he.mono (by unfold u; linarith only), fun _ => ?_⟩
    have weak : AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
        (p (Raw.of (L.pow n) (tpow v n)).obj) := by
      refine low.mono ?_
      rw [block, p.pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) (Nat.cast_nonneg _)
    exact (cost_other e weak).trans (by linarith only [hM])
  | true =>
    simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
    refine ⟨?_, low.mono ?_⟩
    · rw [sub_eq_add_neg (tpow v n)]
      refine (((fit t).pow n).add (he.neg.mono ?_)).mono ?_
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le)
          (Nat.cast_nonneg _)
      · unfold u
        linarith only [Nat.cast_nonneg (α:=ℝ) M]
    · rw [block, p.pow, mul_left_comm r, rC]
      linarith only [room]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorHeight_Plane
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pull _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_scale _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From obstructions on finite sets of sites to the planar height bound
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open Filter

set_option maxHeartbeats 50000

theorem fence_plane {K} [Field K] [NumberField K] (H : Price K Plane)
    (h : ∀ {S} [Finite S] [Nonempty S] (f : S → Plane), FiniteObstruction K S (H.pull f)) :
    FiniteObstruction K Plane H := by
  intro X tX L v hn hv a ha δ hd fail
  -- As in Tensor/Flat/Complete
  obtain ⟨S, _, _, f, g, _, eg⟩ := Tropical.finite_sites _ L.finite_supp
  let M := L.map g
  have e : M.map f = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g:=id) (fun x => eg x)).trans L.map_id
  apply h f M v hn hv a ha δ hd
  have eq : H.pull f (Raw.of M v).obj = H (Raw.of L v).obj := by rw [← e]; rfl
  filter_upwards [fail] with n h
  have en : (M.pow n).map f = L.pow n := by
    simp only [Layout.pow, Layout.map_pi, e]
  intro t
  obtain ⟨w, hw, g⟩ := h t
  refine ⟨w, hw, ?_⟩
  rw [eq]
  intro nz
  have mapnz : Obj.map f (Raw.of (M.pow n) (tpow v n - w)).obj ≠ 0 := by
    simpa using nz
  rw [← en] at g
  exact g mapnz

theorem height_of_fence (K : Subfield ℂ) [NumberField K]
    (H : Price K Plane) (p : Flat.Profile)
    (match_price : ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (v : X → K),
      p.ρ L (K.subtype ∘ v) = H.ρ (Raw.of L v).obj)
    (fence : FiniteObstruction K Plane H) : ThermalPrice.Height K p := by
  intro X tX ne L v hn hv a b δ hd ha fail
  have ice : ThermalPrice.ice p L (K.subtype ∘ v) = H (Raw.of L v).obj * Real.log 2 := by
    rw [ThermalPrice.ice, match_price, H.ρ_of (mt Raw.obj_zero.mp hn),
      Real.log_rpow (by norm_num)]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u (t : LocalIndex K) : ℝ := t.elim b a / Real.log 2
  have hu : tax u < 0 := by
    rw [tax_neg_iff]
    simp only [u, Option.elim, ← add_div, ← Finset.sum_div]
    exact div_neg_of_neg_of_pos ha hp
  apply fence L v hn hv u hu (δ / Real.log 2) (div_pos hd hp)
  filter_upwards [fail] with n h
  have cheap (e : (Fin n → X) → K)
      (he : p.ρ (L.pow n) (K.subtype ∘ (tpow v n - e)) ≤
        Real.exp (n * (ThermalPrice.ice p L (K.subtype ∘ v) - δ))) :
      AtMost H (Raw.of (L.pow n) (tpow v n - e)).obj
        (n * (H (Raw.of L v).obj - δ / Real.log 2)) := by
    intro nz
    rw [match_price, H.ρ_of nz, ice, Real.rpow_def_of_pos (by norm_num),
      mul_comm (Real.log 2), Real.exp_le_exp] at he
    apply le_of_mul_le_mul_right _ hp
    rwa [mul_assoc (n:ℝ), sub_mul, div_mul_cancel₀ δ hp.ne']
  have conv (t) : 2 ^ (n * u t) = Real.exp (n * t.elim b a) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_left_comm, mul_comm (Real.log 2),
      div_mul_cancel₀ _ hp.ne']
  intro t
  cases t with
  | none =>
    obtain ⟨e, he, k, d, odd, sz, hi⟩ := h.2
    refine ⟨e, fun i => ⟨-k, ?_, d, odd, hi i⟩, cheap e he⟩
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
    rw [conv, Real.rpow_intCast]
    exact sz
  | some σ =>
    obtain ⟨e, he, sz⟩ := h.1 σ
    refine ⟨e, ?_, cheap e he⟩
    rw [LocalBound, conv]
    exact (ThermalPrice.eu_sq (σ ∘ e)).symm.trans_le
      (pow_le_pow_left₀ (ThermalPrice.eu_nonneg _) sz 2)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Labels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

/-! ### Shared selection -/

/-! ### The power unit and comparison -/

def coin (K S : Type) [Field K] [Finite S] : Obj K S :=
  (Raw.label K id (Fin 2)).obj

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

/-! ### Sharp shared-label summation -/

/-! ### Wire laws in the complex case -/
open WireGeometry

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end


