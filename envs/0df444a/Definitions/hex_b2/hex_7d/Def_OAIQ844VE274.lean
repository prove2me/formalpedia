-- Prove2me | Definitions.hex_b2.hex_7d.Def_OAIQ844VE274
-- name    : OAIQ844VE274
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:27:31.548303+00:00
-- url     : https://prove2.me/theorems/b27d2685-3845-5fba-ad09-6c22baef7775
-- title:
--   Definitions bundle OAIQ844VE274 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 302 declarations of OpenAI's Lean: 299 definitions and 3 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Clause.exists_iff`, `OAI.NumberTheory.EffectiveVojta.Generator.map`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_63`, `OAI.NumberTheory.EffectiveVojta.Poly.shadow_eqs`, `OAI.NumberTheory.EffectiveVojta.Presentation.Local`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1024`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1025`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1027`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1029`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1032`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1033`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1037`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1042`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1045`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1046`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1052`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1054`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1055`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1058`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1067`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1068`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1072`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1073`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_0`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_1`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_10`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_136`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_137`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_138`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_139`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_141`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_146`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_147`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_153`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_154`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_155`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_156`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_157`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_158`, `OAI.NumberTheory.Transcendence.Effective.ec91050_3038_1_16` and 259 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_FinitePresentations`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/FinitePresentations.lean), [`EffectiveVojta_InterpretingHeights`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/InterpretingHeights.lean), [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_ProjectiveHeights`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ProjectiveHeights.lean), [`Transcendence_Eff_Finsupp`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Finsupp.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE260`, `OAIQ844VE261` and `OAIQ844VE262` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE287`, `OAIQ844VE290` and `OAIQ844VE298`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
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
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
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
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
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
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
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
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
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
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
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
import Definitions.hex_71.hex_c8.Def_OAIQ844VE260
import Definitions.hex_f0.hex_7d.Def_OAIQ844VE261
import Definitions.hex_db.hex_9d.Def_OAIQ844VE262

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Finsupp
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective finitely supported functions

Builds on the sparse representation, including semidecidable equality
over semidecidable label and coefficient types.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open _root_.OAI.NumberTheory.Transcendence.Effective.Vector


variable {ι M : Type*} [AddCommMonoid M]

universe u_3 u_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1024.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_983.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1025.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_984.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1027.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_991.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1029.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_986.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1032.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_987.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1033.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_992.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1037.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_1001.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1042.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_1004.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1045 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_998 token token_1 token_2 token_3 token_4 token_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1046.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_1013.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1052.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_1012.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1054.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_1017.{ec_u_3, ec_u_4} ι M h a b x x_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1055.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_1015.{ec_u_3, ec_u_4} ι M h a b x x_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1058 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_1010 token token_1 token_2 token_3 token_4 token_5 token_6

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1067.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_368.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1068.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (d : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) d) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) d)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (d : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_372.{ec_u_3, ec_u_4} ι M h d

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1072.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_240.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1073.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (d : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) d) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) d)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (d : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_247.{ec_u_3, ec_u_4} ι M h d

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_0 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_1 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_2 :
    Prop → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_3 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec91050_3038_1_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_5 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec91050_3038_1_3

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_6 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec91050_3038_1_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_7 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec91050_3038_1_6

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_8 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prop → Prop) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_9 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_10 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_16 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ ec91050_3038_1_8) And

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_17 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_3038_1_16 OAI.NumberTheory.Transcendence.Effective.eff_and

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_18 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} β inst_1) (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Sum.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_19 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.decEqE.{0} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.decEqE.{0} β inst_1) (@OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Sum.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_25 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (α → Sum.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (val : α) ↦ Sum.{0, 0} α β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1) (@Sum.inl.{0, 0} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_26 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (β → Sum.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} β (fun (val : β) ↦ Sum.{0, 0} α β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1) (@Sum.inr.{0, 0} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_27 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} α inst) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} ((α → Prop) → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (α → Prop) (fun (p : α → Prop) ↦ Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (a : α) ↦ Prop) inst fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x : α → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : α → Prop) ↦ ∀ (x : α), p x)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_31 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} α inst) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} ((α → Prop) → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (α → Prop) (fun (p : α → Prop) ↦ Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (a : α) ↦ Prop) inst fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x : α → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : α → Prop) ↦ @Exists.{1} α fun (x : α) ↦ p x)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_33.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (α : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 2} (Type ec_u_4) fun (β : Type ec_u_4) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_3 + 1) (ec_u_4 + 1)} (Prod.{ec_u_3, ec_u_4} α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_3 + 1) (ec_u_4 + 1), ec_u_4} (Prod.{ec_u_3, ec_u_4} α β) (fun (self : Prod.{ec_u_3, ec_u_4} α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_3, ec_u_4} α β inst inst_1) fun (x : Prod.{ec_u_3, ec_u_4} α β) ↦ inst_1) (@Prod.snd.{ec_u_3, ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_34.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (α : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 2} (Type ec_u_4) fun (β : Type ec_u_4) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_3 + 1) (ec_u_4 + 1)} (Prod.{ec_u_3, ec_u_4} α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_3 + 1) (ec_u_4 + 1), ec_u_3} (Prod.{ec_u_3, ec_u_4} α β) (fun (self : Prod.{ec_u_3, ec_u_4} α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_3, ec_u_4} α β inst inst_1) fun (x : Prod.{ec_u_3, ec_u_4} α β) ↦ inst) (@Prod.fst.{ec_u_3, ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_39 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (α → Type) fun (β : α → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((a : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β a)) fun [inst_1 : (a : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β a)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.finData.{0} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} α inst fun (a : α) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (β a) (inst_1 a)) (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} ((a : α) → β a) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α β inst inst_1)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_42.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 2} (α → Type (max ec_u_3 ec_u_4)) fun (β : α → Type (max ec_u_3 ec_u_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 1} ((x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)) fun [inst_1 : (x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_3 ec_u_4) + 1} (@Sigma.{0, max ec_u_3 ec_u_4} α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_3 ec_u_4) + 1, 0} (@Sigma.{0, max ec_u_3 ec_u_4} α β) (fun (self : @Sigma.{0, max ec_u_3 ec_u_4} α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repSigma.{0, max ec_u_3 ec_u_4} α β inst inst_1) fun (x : @Sigma.{0, max ec_u_3 ec_u_4} α β) ↦ inst) (@Sigma.fst.{0, max ec_u_3 ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_49.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 2} (α → Type (max ec_u_3 ec_u_4)) fun (β : α → Type (max ec_u_3 ec_u_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 1} ((x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)) fun [inst_1 : (x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_3 ec_u_4) + 1} ((self : @Sigma.{0, max ec_u_3 ec_u_4} α β) → β (@Sigma.fst.{0, max ec_u_3 ec_u_4} α β self)) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_3 ec_u_4) + 1, max ec_u_3 ec_u_4} (@Sigma.{0, max ec_u_3 ec_u_4} α β) (fun (self : @Sigma.{0, max ec_u_3 ec_u_4} α β) ↦ β (@Sigma.fst.{0, max ec_u_3 ec_u_4} α β self)) (@OAI.NumberTheory.Transcendence.Effective.repSigma.{0, max ec_u_3 ec_u_4} α β inst inst_1) fun (x : @Sigma.{0, max ec_u_3 ec_u_4} α β) ↦ inst_1 (@Sigma.fst.{0, max ec_u_3 ec_u_4} α β x)) (@Sigma.snd.{0, max ec_u_3 ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_53.{ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (γ : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} γ) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} γ] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} ((α → γ) → (β → γ) → Sum.{0, 0} α β → γ) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_3 + 1, ec_u_3} (α → γ) (fun (f : α → γ) ↦ (β → γ) → Sum.{0, 0} α β → γ) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} α (fun (a : α) ↦ γ) inst fun (x : α) ↦ inst_2) fun (x : α → γ) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_3 + 1, ec_u_3} (β → γ) (fun (g : β → γ) ↦ Sum.{0, 0} α β → γ) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} β (fun (a : β) ↦ γ) inst_1 fun (x : β) ↦ inst_2) fun (x : β → γ) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} (Sum.{0, 0} α β) (fun (a : Sum.{0, 0} α β) ↦ γ) (@OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1) fun (x : Sum.{0, 0} α β) ↦ inst_2) (@Sum.elim.{0, 0, ec_u_3 + 1} α β γ)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_136.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_137.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_4 + 1} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_138.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_139.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_141.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_146.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @Sigma.fst.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_147.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @Sigma.snd.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_153 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_154.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_137.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_155.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_141.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_156.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_138.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_157.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_139.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_158.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_136.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_160.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_146.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_162 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_3038_1_153 token)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_163.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_147.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_169 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_162 token token_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_170.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_155.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_171.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_154.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_172.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_157.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_173.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_158.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_174.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_156.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_176 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_3038_1_169 token token_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_178.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_163.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_179.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_160.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_185.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_171.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_186.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_172.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_187 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_169 token token_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_188.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_170.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_189.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_174.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_190.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_173.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_193 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_176 token token_1 token_2

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_194.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_179.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_195.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_178.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_196 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_3038_1_193 token token_1 token_2)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_208.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_188.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_209.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_185.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_210.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_190.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_211.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_186.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_212.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_189.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_215 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_193 token token_1 token_2

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_216.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_195.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_218.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_194.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_219 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_196 token token_1 token_2 token_3

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_222 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_3038_1_219 token token_1 token_2 token_3)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_231.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_3038_1_170.{ec_u_4} M h) → @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_3038_1_188.{ec_u_4} M h) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (x : @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_3038_1_170.{ec_u_4} M h)) (y : @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_3038_1_188.{ec_u_4} M h)) ↦ ec91050_3038_1_2 (@Eq.{(max ec_u_4 ec_u_3) + 1} (@Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_3038_1_208.{ec_u_4} M h)) x y)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_233.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_208.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_234.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_212.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_235.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_211.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_236.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_209.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_237.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_210.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_239.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_218.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_242.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_216.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_246.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_3038_1_170.{ec_u_4} M h) → @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_3038_1_188.{ec_u_4} M h) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (x : @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_3038_1_170.{ec_u_4} M h)) (y : @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_3038_1_188.{ec_u_4} M h)) ↦ ec91050_3038_1_231.{ec_u_3, ec_u_4} ι M h x y

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_247 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_222 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_263 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_3038_1_247 token token_1 token_2 token_3 token_4)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_291.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_236.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_292.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_233.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_293.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_237.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_294.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_234.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_295.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_235.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_296.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_242.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_297.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_239.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_301.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_296.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_303.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_297.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_308 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_263 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_311.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_0 (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_324 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_247 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_327.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ OAI.NumberTheory.Transcendence.Effective.repFin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_332.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → {M_1 : Type ec_u_4} → (inst : AddCommMonoid.{ec_u_4} M_1) → (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → β) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M_1 (@AddZero.toZero.{ec_u_4} M_1 (@AddZeroClass.toAddZero.{ec_u_4} M_1 (@AddMonoid.toAddZeroClass.{ec_u_4} M_1 (@AddCommMonoid.toAddMonoid.{ec_u_4} M_1 inst)))) → @Finsupp.{0, ec_u_4} β M_1 (@AddZero.toZero.{ec_u_4} M_1 (@AddZeroClass.toAddZero.{ec_u_4} M_1 (@AddMonoid.toAddZeroClass.{ec_u_4} M_1 (@AddCommMonoid.toAddMonoid.{ec_u_4} M_1 inst)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, 0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_333.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} β → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) β) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_334.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → {δ : Type ec_u_3} → (β → δ) → (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → β) → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → δ :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @Function.comp.{1, 1, ec_u_3 + 1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_335.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) β :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @Sum.inl.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_336.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → β → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) β :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @Sum.inr.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_339.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → {γ : Type ec_u_3} → (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → γ) → (β → γ) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) β → γ :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @Sum.elim.{0, 0, ec_u_3 + 1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_341.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, ec_u_3, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_348.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (ec91050_3038_1_327.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_352.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_3038_1_292.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @Prod.snd.{ec_u_3, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_3038_1_292.{ec_u_4} M h)) (ec91050_3038_1_301.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_353.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @Prod.fst.{ec_u_3, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_3038_1_292.{ec_u_4} M h)) (ec91050_3038_1_301.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_354.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (fun (a : Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) ↦ ι) (ec91050_3038_1_327.{ec_u_3, ec_u_4} ι M h a) fun (x : Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) ↦ h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_358.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) (ec91050_3038_1_354.{ec_u_3, ec_u_4} ι M h h_1 a) (ec91050_3038_1_353.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_361.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_292.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_362.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_294.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_363.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_291.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_364.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_293.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_365.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_295.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_368.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) self)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_296.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_369.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_297.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_371.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → {M_1 : Type ec_u_4} → (inst : AddCommMonoid.{ec_u_4} M_1) → (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → β) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M_1 (@AddZero.toZero.{ec_u_4} M_1 (@AddZeroClass.toAddZero.{ec_u_4} M_1 (@AddMonoid.toAddZeroClass.{ec_u_4} M_1 (@AddCommMonoid.toAddMonoid.{ec_u_4} M_1 inst)))) → @Finsupp.{0, ec_u_4} β M_1 (@AddZero.toZero.{ec_u_4} M_1 (@AddZeroClass.toAddZero.{ec_u_4} M_1 (@AddMonoid.toAddZeroClass.{ec_u_4} M_1 (@AddCommMonoid.toAddMonoid.{ec_u_4} M_1 inst)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @ec91050_3038_1_332.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_372.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} β → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) β) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @ec91050_3038_1_333.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_373.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) β :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @ec91050_3038_1_335.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_374.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → β → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) β :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @ec91050_3038_1_336.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_375.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → {δ : Type ec_u_3} → (β → δ) → (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → β) → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → δ :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @ec91050_3038_1_334.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_376.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_353.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_377.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_327.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_378.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_348.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_380.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_3038_1_292.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_352.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_381.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_301.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_382.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_341.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_383.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → {β : Type} → {γ : Type ec_u_3} → (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → γ) → (β → γ) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) β → γ :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ @ec91050_3038_1_339.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_399.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_354.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_405 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_308 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_407 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_324 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_411.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_358.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_425.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_365.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_426.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_364.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_427.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_363.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_428.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_361.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_429.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_362.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_433.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_376.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_434.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_378.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_435.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_377.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_437.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_381.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_438.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_3038_1_292.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_380.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_439.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_382.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_440.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) b)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_368.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_441.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_369.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_442 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_405 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_445 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_407 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_447.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_411.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_449.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_399.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_451.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ OAI.NumberTheory.Transcendence.Effective.repFin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_452.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_0 (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_463.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, ec_u_3, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_464.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @ec91050_3038_1_374.{ec_u_3, ec_u_4} ι M h a (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_465.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @ec91050_3038_1_373.{ec_u_3, ec_u_4} ι M h a (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_468.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) (ec91050_3038_1_451.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_469.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) (ec91050_3038_1_451.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_471.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → {β : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Type} → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → ((x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → β x) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_473.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @ec91050_3038_1_383.{ec_u_3, ec_u_4} ι M h a (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) ι (ec91050_3038_1_433.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_474.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → FunLike.{ec_u_4 + 1, 1, ec_u_4 + 1} (@Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h)) (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @Finsupp.instFunLike.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_475.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @ec91050_3038_1_372.{ec_u_3, ec_u_4} ι M h a (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) (ec91050_3038_1_435.{ec_u_3, ec_u_4} ι M h a) (ec91050_3038_1_451.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_476.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_3038_1_428.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @Prod.snd.{ec_u_3, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_3038_1_428.{ec_u_4} M h)) (ec91050_3038_1_440.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_477.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @Prod.fst.{ec_u_3, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_3038_1_428.{ec_u_4} M h)) (ec91050_3038_1_440.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_478.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) (fun (a : Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) ↦ ι) (ec91050_3038_1_451.{ec_u_3, ec_u_4} ι M h b) fun (x : Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) ↦ h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_479.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, 0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_481.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @ec91050_3038_1_371.{ec_u_3, ec_u_4} ι M h a (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M h (ec91050_3038_1_465.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_482.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, 0, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M h (ec91050_3038_1_464.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_483.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_484.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_485.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_486.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_488.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_481.{ec_u_3, ec_u_4} ι M h a b (ec91050_3038_1_438.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_490.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_473.{ec_u_3, ec_u_4} ι M h a b (ec91050_3038_1_477.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_491.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec91050_3038_1_468.{ec_u_3, ec_u_4} ι M h b) (ec91050_3038_1_485.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_493.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_482.{ec_u_3, ec_u_4} ι M h a b (ec91050_3038_1_476.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_494.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, ec_u_3, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ι M h (ec91050_3038_1_490.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_496.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι) (ec91050_3038_1_478.{ec_u_3, ec_u_4} ι M h h_1 b) (ec91050_3038_1_477.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_498.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (fun (a : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ ι) (ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b) fun (x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_499.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @DFunLike.coe.{ec_u_4 + 1, 1, ec_u_4 + 1} (@Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h)) (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (fun (x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ M) (ec91050_3038_1_474.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_500.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Prop) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @ec91050_3038_1_471.{ec_u_3, ec_u_4} ι M h a b (fun (a : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ Prop) (ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b) fun (x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.repProp

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_501.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @DFunLike.coe.{ec_u_4 + 1, 1, ec_u_4 + 1} (@Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h)) (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (fun (x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ M) (ec91050_3038_1_474.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_502.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_4 + 1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (fun (a : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ M) (ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b) fun (x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ h_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_503.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Prop) (ec91050_3038_1_500.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_504.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_439.{ec_u_3, ec_u_4} ι M h a (@ec91050_3038_1_375.{ec_u_3, ec_u_4} ι M h a (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ι (ec91050_3038_1_490.{ec_u_3, ec_u_4} ι M h a b) (ec91050_3038_1_465.{ec_u_3, ec_u_4} ι M h a b)) (ec91050_3038_1_438.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_505.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b) fun (a_1 : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_3038_1_485.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_508.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_494.{ec_u_3, ec_u_4} ι M h a b (ec91050_3038_1_488.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_509.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @ec91050_3038_1_471.{ec_u_3, ec_u_4} ι M h a b (fun (a_1 : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b) (ec91050_3038_1_483.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_510.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_463.{ec_u_3, ec_u_4} ι M h b (@Function.comp.{1, 1, ec_u_3 + 1} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ι (ec91050_3038_1_490.{ec_u_3, ec_u_4} ι M h a b) (ec91050_3038_1_464.{ec_u_3, ec_u_4} ι M h a b)) (ec91050_3038_1_476.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_511.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_494.{ec_u_3, ec_u_4} ι M h a b (ec91050_3038_1_493.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_513.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (ec91050_3038_1_509.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_514.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (ec91050_3038_1_509.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_517.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → Prop) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) (fun (a : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ Prop) (ec91050_3038_1_509.{ec_u_3, ec_u_4} ι M h a b) fun (x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.repProp

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_519.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_2 (@Exists.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) fun (x : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) ↦ And (∀ (i : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_3 + 1} ι (ec91050_3038_1_490.{ec_u_3, ec_u_4} ι M h a b (x i)) (ec91050_3038_1_490.{ec_u_3, ec_u_4} ι M h a b i)) (∀ (i : Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_4 + 1} M (ec91050_3038_1_499.{ec_u_3, ec_u_4} ι M h a b (ec91050_3038_1_479.{ec_u_3, ec_u_4} ι M h a b x (ec91050_3038_1_488.{ec_u_3, ec_u_4} ι M h a b)) i) (ec91050_3038_1_499.{ec_u_3, ec_u_4} ι M h a b (ec91050_3038_1_479.{ec_u_3, ec_u_4} ι M h a b x (ec91050_3038_1_493.{ec_u_3, ec_u_4} ι M h a b)) i)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_520.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_425.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_521.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_428.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_522.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_429.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_523.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_426.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_524.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_427.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_528.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_434.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_529.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_3038_1_428.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_476.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_530.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) b)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_440.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_531.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_3038_1_292.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_438.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_532.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_437.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_533.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_451.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_534.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_433.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_535.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_435.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_537.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_468.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_538.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_477.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_540.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_464.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_541.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_514.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_542.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_447.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_546.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_490.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_547.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_513.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_548.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_511.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_549.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_505.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_550.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_478.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_551.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_479.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_554.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_503.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_555.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_510.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_556.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_504.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_558.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_475.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_559.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_508.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_560.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_465.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_562.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_484.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_563.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_496.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_566.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_501.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_568 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_442 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_569.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_499.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_570.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_519.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_572.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_493.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_573.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → Prop) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_517.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_574 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_445 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_575.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_488.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_577.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_449.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_579.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_486.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_580.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_485.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_583.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_502.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_589.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_498.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_596.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_524.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_597.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_523.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_598.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_521.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_599.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_522.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_600.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_520.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_604.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_533.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_605.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_528.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_606.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_537.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_607.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_532.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_608.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) b)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_530.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_609.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_535.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_610.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_3038_1_428.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_529.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_612.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_538.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_613.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_3038_1_292.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_531.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_614.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_577.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_616.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_559.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_617.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → Prop) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_573.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_620.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_563.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_622.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_570.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_624.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_579.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_626.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_572.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_629.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_549.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_630.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_575.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_632.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_562.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_633.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_566.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_634.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_547.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_635.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_546.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_636.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_548.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_637.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_551.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_638 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_574 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_639.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_541.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_640.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_580.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_643.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_550.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_644 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_3038_1_568 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_645.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_558.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_646.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_554.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_647.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_542.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_648.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_560.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_650.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_556.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_651.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_540.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_653.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_3038_1_428.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_569.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_654.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_555.{ec_u_3, ec_u_4} ι M h a b

universe u_5

universe u_6

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_FinitePresentations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpreting finite presentations

Evaluation of a quoted polynomial agrees with evaluation in the interpreted field.
For recipes, the fixed arities force the internal lists of witnesses and outputs
to have standard length. These compatibility results are uniform in the codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel
universe u

variable {C : Type u} (F : Fam C) [∀ c, Field (F c)]

namespace Poly

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def shadow_eqs :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (ps : List Poly) (β : M.ty F) (xs : List (M.ty F)),
        M.eqs (M.quote ps) β (M.list xs) ↔
        ∀ p ∈ ps, p.eval β xs = 0 := by
  exact (by rename_i ec_h0; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly C M F ec_h0 (ec46982_4716_1_33 C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 inst_1) p β xs)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws C M F ec_h0] (ps : List OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqs C M F ec_h0 (ec46982_4716_1_34 C M ps) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F xs)) (∀ (p : OAI.NumberTheory.EffectiveVojta.Poly), @Membership.mem OAI.NumberTheory.EffectiveVojta.Poly (List OAI.NumberTheory.EffectiveVojta.Poly) (@List.instMembership OAI.NumberTheory.EffectiveVojta.Poly) ps p → @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 inst_1) p β xs) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M F (ec46982_4716_1_18 C F ec_h0)))))) (@OAI.NumberTheory.EffectiveVojta.Poly.shadow C F ec_h0) (ec46982_4716_1_56 C F ec_h0)))

end Poly

namespace Clause

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Existential quantifier over the auxiliary tuple. -/
def exists_iff :
    Event fun M : ManySortedModel C =>
      ∀ (n : ℕ) (P : M.ty F.list → Prop),
        (∃ Y, M.llength (A := F) Y = (n : M.N) ∧ P Y) ↔
          ∃ ys, ys.length = n ∧ P (M.list ys) := by
  exact (by rename_i ec_h0; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) l))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (n : Nat) (P : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F) → Prop), Iff (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y))
    (@Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.length_list C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (n : Nat) (l : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F l) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n) → @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) xs) n) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F xs) l)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀
    (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) l))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (n : Nat) (P : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F) → Prop), Iff (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) (@Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat
    (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.exists_list C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (n : Nat) (l : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F l) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n) → @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) xs) n) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F xs) l)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) l))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (n : Nat) (P : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F) → Prop), Iff (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) (@Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))))) fun
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (ticket : ∀ (n : Nat) (l : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F l) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n) → @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) xs) n) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F xs) l)) (ticket_1 : ∀ (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) l)))
    (n : Nat) (P : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F) → Prop) ↦ @Iff.intro (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) (@Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (fun (a : @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) ↦ @Exists.casesOn (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) (fun (x : @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) ↦ @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n)
    (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) a fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (h : And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) ↦ @And.casesOn (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y) (fun (x : And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) ↦ @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n)
    (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) h fun (h : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (hY : P Y) ↦ @Exists.casesOn (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (fun (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) xs) n) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F xs) Y)) (fun (x : @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) xs) n) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F xs) Y)) ↦ @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n)
    (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (ticket n Y h) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (h_1 : And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) Y)) ↦ @And.casesOn (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) Y) (fun (x : And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) Y)) ↦ @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) h_1 fun (len : @Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (right : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) Y) ↦ @Eq.ndrec (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) (fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n) → P Y → @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (fun (h : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n))
    (hY : P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)) ↦ @Exists.intro (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) ys (@And.intro (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)) len hY)) Y right h hY) fun (a : @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) ↦ @Exists.casesOn (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (fun (x : @Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n)
    (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) a fun (ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (h : And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) ↦ @And.casesOn (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)) (fun (x : And (@Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) h fun (left : @Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) n) (h : P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)) ↦ @Eq.ndrec Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys) (fun (n : Nat) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (P Y)) (@Exists.intro (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (fun (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F Y)
    (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys))) (P Y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) (@And.intro (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ys))) (P (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)) (ticket_1 ys) h)) n left))))

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_6 :
    ∀ {β : Type} {motive : Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β → Prop} (t : Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β), (∀ (fst : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (snd : β), motive (@Prod.mk.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β fst snd)) → motive t :=
  @Prod.casesOn.{0, 0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

end Clause

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_InterpretingHeights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of generating systems

`Generator.valueLists_eq` identifies the possible lists of values with
unit multiples of the evaluation tuple in line bundle coordinates.
Such lists always exist and give the same height. The height is invariant
under extension of algebraic fields.
-/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)

open scoped OAI.NumberTheory.Vojta.FixedRank

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}} (G : Generator Y) {L : Y.Line}

theorem Generator.generates (e : G.L ≅ sheaf L) :
    L.Generates (fun i => raw e (G.s i)) :=
  ⟨fun _ => raw_reg e _, fun y =>
    let ⟨i, h⟩ := G.gen y
    ⟨i, (raw_generates e _ _ _).mp h⟩⟩

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}

@[reducible] noncomputable def ec97860_945_1_63 :
    Nat :=
  ec97860_945_1_58 (nat_lit 1)

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProjectiveHeights
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective interpretation of heights

The generating sections determine a unique map to projective space by
their values on points over local rings. Local tuples defining this map
give a recipe for the height.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}}

namespace Generator
variable (G : Generator Y)

theorem existsUnique_defines : ∃! j, G.Defines j := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  obtain ⟨j, hj⟩ := PSpace.exists_hom (G.generates e)
  have h : G.Defines j := by
    intro R _ _ y v
    rw [G.valueLists_eq e]
    constructor
    · intro hv
      obtain ⟨u, rfl⟩ := (hj.rep y).exists_unit_smul hv
      exact ⟨u, rfl⟩
    · rintro ⟨u, hu⟩
      rw [List.ofFn_injective hu]
      exact (hj.rep y).unit_smul u
  refine ⟨j, h, fun k hk => ?_⟩
  exact k.ext_ptOs j fun y =>
    let rep := hj.rep (Y.ptOs y)
    ((hk _ _).mpr ((h _ _).mp rep)).unique rep

def map : Y ⟶ PSpace (Fin G.n) :=
  G.existsUnique_defines.exists.choose

end Generator

variable {K : Type} [Field K] {ρ : Y ⟶ Sp K}
variable {L : Y.Modules} (P : Presentation L)

namespace Presentation

/-- Literal height presentation: local tuples in recipe syntax. -/
@[expose] def Local (a : Patch ρ) (α : K) (c : HeightCode) : Prop :=
  LocalLaws a α P.pos.map (Equiv.refl _) c.1 ∧ LocalLaws a α P.neg.map (Equiv.refl _) c.2

end Presentation

end OAI.NumberTheory.EffectiveVojta
end
end
end


