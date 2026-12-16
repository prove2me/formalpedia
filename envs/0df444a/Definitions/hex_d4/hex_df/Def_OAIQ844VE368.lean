-- Prove2me | Definitions.hex_d4.hex_df.Def_OAIQ844VE368
-- name    : OAIQ844VE368
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:22:52.418214+00:00
-- url     : https://prove2.me/theorems/d4df500e-4025-5e1d-93f1-c38cb6776023
-- title:
--   Definitions bundle OAIQ844VE368 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 141 declarations of OpenAI's Lean: 128 definitions and 13 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_80`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4683`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4687`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4698`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4716`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4729`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4733`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4799`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4800`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4801`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4803`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4806`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4810`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4812`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4818`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4823`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4830`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4833`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4836`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4842`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4855`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4866`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4870`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4871`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4873`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4874`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4875`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4880`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4886`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4890`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4892`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4901`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4903`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4907`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4908`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4910`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4921`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4924`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4928` and 88 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HeightReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HeightReading/Transfer.lean), [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE357`, `OAIQ844VE358`, `OAIQ844VE359`, `OAIQ844VE360` and `OAIQ844VE364` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE374`, `OAIQ844VE375`, `OAIQ844VE376`, `OAIQ844VE377`, `OAIQ844VE378`, `OAIQ844VE379` and `OAIQ844VE380`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_4d.hex_89.Def_OAIQ844VE357
import Definitions.hex_50.hex_00.Def_OAIQ844VE358
import Definitions.hex_a4.hex_15.Def_OAIQ844VE359
import Definitions.hex_e0.hex_67.Def_OAIQ844VE360
import Definitions.hex_14.hex_3e.Def_OAIQ844VE364

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HeightReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring height bounds

Transfer of the coordinate recipes and their realization promise
identify the local maxima with costs on generated line bundles.
Subtraction and descent from the proper lift give an adelic bound for
the specified line bundle at the external point.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.HeightReading

open AlgebraicGeometry CategoryTheory
open ManySortedModel Geometry

universe u
variable {C : Type u} (F : Fam C)
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)]

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_96.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_74.{ec_u} C F M Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_113 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} (w : Fin (ec31920_2212_1_19 Y G)), p w → @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_87 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_123.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_96.{ec_u} C F M Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_132 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} (w : Fin (ec31920_2212_1_19 Y G)), p w → @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_113 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_142.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_123.{ec_u} C F M Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_156 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} (w : Fin (ec31920_2212_1_19 Y G)), p w → @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_132 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_162.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_142.{ec_u} C F M Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_174 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} (w : Fin (ec31920_2212_1_19 Y G)), p w → @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_156 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_179 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)), @OAI.NumberTheory.Transcendence.LineBundle.Generates.{0} Y (Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) L fun (i : Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) ↦ @OAI.NumberTheory.Vojta.Comparison.raw Y L (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) e (@Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))))))) (@OAI.NumberTheory.EffectiveVojta.Generator.s Y G i) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) ↦ @OAI.NumberTheory.EffectiveVojta.Generator.generates Y G L e

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_184.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_162.{ec_u} C F M Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_196 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} (w : Fin (ec31920_2212_1_19 Y G)), p w → @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_174 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_200 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)), @OAI.NumberTheory.Transcendence.LineBundle.Generates.{0} Y (Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) L fun (i : Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) ↦ @OAI.NumberTheory.Vojta.Comparison.raw Y L (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) e (@Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))))))) (@OAI.NumberTheory.EffectiveVojta.Generator.s Y G i) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) ↦ ec31920_2212_1_179 Y G L e

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_207.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_184.{ec_u} C F M Y G

end OAI.NumberTheory.EffectiveVojta.HeightReading
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_115

end

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_80 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → AddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid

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
@[reducible] noncomputable def ec27162_8072_1_4683 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4477 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4687 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B T : Real) ↦ ec27162_8072_1_4471 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4698 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_4422 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4716 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4560 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4729 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4490 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4733 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4488 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4799 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4431 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4800 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4542 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4801 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_4557 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4803 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_4520 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4806 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4523 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4810 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4547 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4812 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_4510 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4818 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_4528 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4823 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_4511 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4830 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_4529 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4833 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4508 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4836 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4546 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4842 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_4433 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4855 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_4372 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4866 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_4461 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4870 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1202) :=
  fun (H c B : Real) ↦ ec27162_8072_1_4566 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4871 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4571 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4873 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4569 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4874 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4565 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4875 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1126) :=
  fun (H c B : Real) ↦ ec27162_8072_1_4564 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4880 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4562 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4886 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4573 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4890 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1333) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4595 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4892 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4577 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4901 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1425) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4620 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4903 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1262) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4607 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4907 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1288) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4584 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4908 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1362) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4594 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4910 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4600 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4921 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4612 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4924 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4592 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4928 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1287) :=
  fun (H B K T : Real) ↦ ec27162_8072_1_4581 H B K T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4970 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1330) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4665 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4978 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1423) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4672 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4985 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4677 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4990 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1649) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4667 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5009 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_4842 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5016 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4733 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5020 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_4812 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5022 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4729 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5031 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_4823 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_5043 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_4788 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5045 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4810 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5054 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4833 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5060 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_4855 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5064 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_4830 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5084 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4806 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5090 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_4719 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5094 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_212) :=
  fun (B T : Real) ↦ ec27162_8072_1_4730 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5109 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4716 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5113 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_4803 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5116 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4799 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5118 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_4698 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_5121 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4683 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5124 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4800 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5125 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_4801 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5126 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B T : Real) ↦ ec27162_8072_1_4687 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5127 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_4818 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5143 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_4774 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5149 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_4866 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_5150 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4836 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5177 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4871 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5180 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4874 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5182 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1126) :=
  fun (H c B : Real) ↦ ec27162_8072_1_4875 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_5183 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1202) :=
  fun (H c B : Real) ↦ ec27162_8072_1_4870 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_5184 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4873 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5186 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4880 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5190 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1425) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4901 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5195 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1288) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4907 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5198 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4892 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5202 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4921 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5204 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1362) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4908 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5209 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4886 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5214 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1262) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4903 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5221 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1287) :=
  fun (H B K T : Real) ↦ ec27162_8072_1_4928 H B K T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5230 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1333) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4890 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5232 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4910 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5233 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4924 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5236 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) Int → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4946 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5237 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4936 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5238 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4945 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5239 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4934 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5240 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4943 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5241 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4935 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5242 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4941 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5245 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4937 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5246 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4933 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5247 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4932 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5249 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4947 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5250 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4942 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5251 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4940 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5252 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4938 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5253 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4944 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5254 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4952 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5256 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4955 A D κ H c S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5257 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4954 A D κ H c S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5258 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4951 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5259 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Int → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) ↦ ec27162_8072_1_4949 A D κ H c S θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5260 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4953 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5265 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Int → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_4963 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_5269 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_4967 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_5270 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_4956 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_5273 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4961 A D κ H c B S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5275 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1649) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4990 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5279 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1423) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4978 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5290 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4985 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5293 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1330) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4970 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5299 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_5016 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5302 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_5124 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5334 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_5022 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5349 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_5150 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5542 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5252 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5543 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5242 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5545 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5245 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5546 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5237 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5547 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5239 A D κ H c S

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1547_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_1547_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec74239_1547_1_37 ec74239_1547_1_30 ec74239_1547_1_330

@[reducible] noncomputable def ec74239_1547_1_386 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_1547_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec74239_1547_1_46 ec74239_1547_1_248 ec74239_1547_1_239

@[reducible] noncomputable def ec74239_1547_1_393 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6856544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6856544) ec74239_1547_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6856544) ec74239_1547_1_34 (ec74239_1547_1_47 P) (ec74239_1547_1_340 P)

@[reducible] noncomputable def ec74239_1547_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec74239_1547_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec74239_1547_1_6 ec74239_1547_1_328 ec74239_1547_1_153

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


