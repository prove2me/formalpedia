-- Prove2me | Definitions.hex_fd.hex_43.Def_OAIQ844VE375
-- name    : OAIQ844VE375
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:29:04.770008+00:00
-- url     : https://prove2.me/theorems/fd43942b-7104-51e3-b4f0-a9ec457acd46
-- title:
--   Definitions bundle OAIQ844VE375 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 369 declarations of OpenAI's Lean: 352 definitions and 17 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5350`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_0`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_1`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_2`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_29`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_3`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_30`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_31`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_32`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_33`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_34`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_35`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_36`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_37`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_38`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_40`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_41`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_42`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_48`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_49`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_51`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_52`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_8`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_103`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_105`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_106`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_107`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_108`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_109`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_110`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_111`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_113`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_114`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_116`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_117`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_118`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_119`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_120`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_121`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_6113_1_122` and 312 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HeightReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HeightReading/Transfer.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`Transcendence_Eff_MvPolynomial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/MvPolynomial.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE367` and `OAIQ844VE368` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE383`, `OAIQ844VE384` and `OAIQ844VE385`.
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
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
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
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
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
import Definitions.hex_56.hex_32.Def_OAIQ844VE367
import Definitions.hex_d4.hex_df.Def_OAIQ844VE368

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_MvPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective multivariate polynomials

* Basic operations inherited from add-monoid algebras. Does not require
  decidable equality on the variables. If the variables and coefficients
  have semidecidable equality, so do polynomials.
* `can_sparse` or `eff_destruct!`: write as a sum of monomials.
  `can_induction`: zero, constants, add and multiply-by-variable.
* `can_liftAdd` for additive functions, `can_lift` for ring homs.
* Substitution, renaming, some degree and support operations,
  and various equivalences for rearranging variables.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Mv

open MvPolynomial


universe u_1 u_2

@[reducible] noncomputable def ec33358_6113_1_78 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_6113_1_79.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_6113_1_41.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_80.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_47.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_81.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_51.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_82.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_38.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_85.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_86.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_87 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_6113_1_78 token)

@[reducible] noncomputable def ec33358_6113_1_88.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_70.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_89.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_45.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_90.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_61.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_91.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_55.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_92.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_43.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_93.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_62.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_6113_1_95.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_64.{ec_u_1, ec_u_2} R σ h h_1 motive

@[reducible] noncomputable def ec33358_6113_1_103.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_77.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_105.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_80.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_106.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_81.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_107.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_82.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_108.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_6113_1_79.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_109.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_76.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_110.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_74.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_111 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_87 token token_1

@[reducible] noncomputable def ec33358_6113_1_113.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_88.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_114.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_90.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_116.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_91.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_117.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_92.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_118.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_86.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_119.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_89.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_120.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_85.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_121 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_6113_1_111 token token_1)

@[reducible] noncomputable def ec33358_6113_1_122.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_93.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_6113_1_125.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_95.{ec_u_1, ec_u_2} R σ h h_1 motive

@[reducible] noncomputable def ec33358_6113_1_131.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_109.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_133.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_105.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_135.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_103.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_136.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_107.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_137.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_106.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_138.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_110.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_139.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_6113_1_108.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_140 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_121 token token_1 token_2

@[reducible] noncomputable def ec33358_6113_1_141.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_119.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_142.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_117.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_143.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_120.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_146.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_116.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_147.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_118.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_148.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_113.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_149.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_114.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_151 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_6113_1_140 token token_1 token_2)

@[reducible] noncomputable def ec33358_6113_1_152.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_122.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_6113_1_155.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_125.{ec_u_1, ec_u_2} R σ h h_1 motive

@[reducible] noncomputable def ec33358_6113_1_163.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_131.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_164.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_133.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_165.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_136.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_166.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_135.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_167.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_6113_1_139.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_168.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_137.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_169.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_138.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_170.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_146.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_171.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_143.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_174.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_141.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_175.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_148.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_176.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_142.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_177.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_147.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_178.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_149.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_179.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_152.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_6113_1_180 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_151 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_6113_1_183.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_155.{ec_u_1, ec_u_2} R σ h h_1 motive

@[reducible] noncomputable def ec33358_6113_1_184 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_6113_1_180 token token_1 token_2 token_3)

@[reducible] noncomputable def ec33358_6113_1_195.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_164.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_197.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_166.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_198.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_168.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_199.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_169.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_200.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_165.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_201.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_6113_1_167.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_202.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_163.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_205.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_175.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_207.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_171.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_208.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_177.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_209.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_178.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_210.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_174.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_211.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_176.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_212.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_170.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_214 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_184 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_6113_1_217.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_183.{ec_u_1, ec_u_2} R σ h h_1 motive

@[reducible] noncomputable def ec33358_6113_1_219.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_205.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_211.{ec_u_1, ec_u_2} R σ h m)

@[reducible] noncomputable def ec33358_6113_1_220.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_200.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_221.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_202.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_222.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_198.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_225.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_197.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_226.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_199.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_227.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_195.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_228.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_212.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_230.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_210.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_231.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_205.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_232.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_207.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_233.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_208.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_234.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_211.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_236.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_6113_1_201.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_6113_1_237.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_209.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_238.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) ↦ ec33358_6113_1_63.{ec_u_1, ec_u_2} R σ h r

@[reducible] noncomputable def ec33358_6113_1_239 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_214 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_6113_1_241.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_217.{ec_u_1, ec_u_2} R σ h h_1 motive

@[reducible] noncomputable def ec33358_6113_1_242.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) ↦ motive (ec33358_6113_1_238.{ec_u_1, ec_u_2} R σ h r)

@[reducible] noncomputable def ec33358_6113_1_245 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_6113_1_239 token token_1 token_2 token_3 token_4)

@[reducible] noncomputable def ec33358_6113_1_247.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (r : R) ↦ motive (ec33358_6113_1_219.{ec_u_1, ec_u_2} R σ h m r)

@[reducible] noncomputable def ec33358_6113_1_249.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (s : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ motive (ec33358_6113_1_231.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_234.{ec_u_1, ec_u_2} R σ h s) r)

@[reducible] noncomputable def ec33358_6113_1_251.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) ↦ ec33358_6113_1_231.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_234.{ec_u_1, ec_u_2} R σ h (@OfNat.ofNat.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (nat_lit 0) (@Zero.toOfNat0.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@Finsupp.instZero.{ec_u_2, 0} σ Nat ec33358_6113_1_2)))) r

@[reducible] noncomputable def ec33358_6113_1_252.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) ↦ motive (ec33358_6113_1_251.{ec_u_1, ec_u_2} R σ h r)

@[reducible] noncomputable def ec33358_6113_1_253.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_225.{ec_u_2} σ h_1 fun (i : σ) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (motive (ec33358_6113_1_231.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_234.{ec_u_1, ec_u_2} R σ h x) r)) (motive (ec33358_6113_1_237.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_231.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_234.{ec_u_1, ec_u_2} R σ h x) r) (ec33358_6113_1_230.{ec_u_1, ec_u_2} R σ h i)))

@[reducible] noncomputable def ec33358_6113_1_255.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_225.{ec_u_2} σ h_1 fun (i : σ) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (motive (ec33358_6113_1_231.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_234.{ec_u_1, ec_u_2} R σ h x) r)) (motive (ec33358_6113_1_231.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_234.{ec_u_1, ec_u_2} R σ h (@HAdd.hAdd.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@instHAdd.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_44.{ec_u_2} σ)) x (@Finsupp.single.{ec_u_2, 0} σ Nat ec33358_6113_1_2 i ec33358_6113_1_5))) r))

@[reducible] noncomputable def ec33358_6113_1_257.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_225.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_259.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_221.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_260.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_222.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_261.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_226.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_262.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_220.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_263.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_227.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_264.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_233.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_265.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_228.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_266.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_234.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_267.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_237.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_268.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_230.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_269.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_231.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_272.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_6113_1_236.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_6113_1_273.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_232.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_274.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) ↦ ec33358_6113_1_238.{ec_u_1, ec_u_2} R σ h r

@[reducible] noncomputable def ec33358_6113_1_275.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) ↦ ec33358_6113_1_251.{ec_u_1, ec_u_2} R σ h r

@[reducible] noncomputable def ec33358_6113_1_276.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) ↦ ec33358_6113_1_242.{ec_u_1, ec_u_2} R σ h motive r

@[reducible] noncomputable def ec33358_6113_1_277.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) ↦ ec33358_6113_1_252.{ec_u_1, ec_u_2} R σ h motive r

@[reducible] noncomputable def ec33358_6113_1_279.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_241.{ec_u_1, ec_u_2} R σ h h_1 motive

@[reducible] noncomputable def ec33358_6113_1_283.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) ↦ ec33358_6113_1_253.{ec_u_1, ec_u_2} R σ h h_1 motive r

@[reducible] noncomputable def ec33358_6113_1_286.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) ↦ ec33358_6113_1_255.{ec_u_1, ec_u_2} R σ h h_1 motive r

@[reducible] noncomputable def ec33358_6113_1_288 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_245 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec33358_6113_1_289.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (r : R) ↦ ec33358_6113_1_247.{ec_u_1, ec_u_2} R σ h motive m r

@[reducible] noncomputable def ec33358_6113_1_294 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_6113_1_288 token token_1 token_2 token_3 token_4 token_5)

@[reducible] noncomputable def ec33358_6113_1_296.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_266.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_297.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_269.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_298.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_265.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_299.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_297.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_296.{ec_u_1, ec_u_2} R σ h m) r

@[reducible] noncomputable def ec33358_6113_1_300.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (motive (ec33358_6113_1_299.{ec_u_1, ec_u_2} R σ h r m))

@[reducible] noncomputable def ec33358_6113_1_301.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_267.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_299.{ec_u_1, ec_u_2} R σ h r m)

@[reducible] noncomputable def ec33358_6113_1_302.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (x : σ) ↦ ec33358_6113_1_300.{ec_u_1, ec_u_2} R σ h motive r m (motive (ec33358_6113_1_301.{ec_u_1, ec_u_2} R σ h r m (ec33358_6113_1_268.{ec_u_1, ec_u_2} R σ h x)))

@[reducible] noncomputable def ec33358_6113_1_303.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (x : σ) ↦ ec33358_6113_1_300.{ec_u_1, ec_u_2} R σ h motive r m (motive (ec33358_6113_1_297.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_296.{ec_u_1, ec_u_2} R σ h (@HAdd.hAdd.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@instHAdd.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_44.{ec_u_2} σ)) m (@Finsupp.single.{ec_u_2, 0} σ Nat ec33358_6113_1_2 x ec33358_6113_1_5))) r))

@[reducible] noncomputable def ec33358_6113_1_304.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_298.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_305.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) ↦ ec33358_6113_1_268.{ec_u_1, ec_u_2} R σ h i

@[reducible] noncomputable def ec33358_6113_1_306.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_301.{ec_u_1, ec_u_2} R σ h r m

@[reducible] noncomputable def ec33358_6113_1_307.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (i : σ) ↦ ec33358_6113_1_306.{ec_u_1, ec_u_2} R σ h r m (ec33358_6113_1_305.{ec_u_1, ec_u_2} R σ h i)

@[reducible] noncomputable def ec33358_6113_1_308.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (i : σ) ↦ ec33358_6113_1_297.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_296.{ec_u_1, ec_u_2} R σ h (@HAdd.hAdd.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (@instHAdd.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_44.{ec_u_2} σ)) m (@Finsupp.single.{ec_u_2, 0} σ Nat ec33358_6113_1_2 i ec33358_6113_1_5))) r

@[reducible] noncomputable def ec33358_6113_1_309.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) ↦ @HPow.hPow.{max ec_u_2 ec_u_1, 0, max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) Nat (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instHPow.{max ec_u_2 ec_u_1, 0} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) Nat (@NPow.toPow.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Monoid.toNPow.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toMonoid.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_304.{ec_u_1, ec_u_2} R σ h))))) (ec33358_6113_1_305.{ec_u_1, ec_u_2} R σ h i) ec33358_6113_1_5

@[reducible] noncomputable def ec33358_6113_1_310.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_260.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_311.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_263.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_312.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_262.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_313.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_259.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_6113_1_314.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_261.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_315.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_273.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_317.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_6113_1_272.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_6113_1_318.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_268.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_319.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_264.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_320.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_266.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_6113_1_323 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_288 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec33358_6113_1_324 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_294 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec33358_6113_1_326.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_269.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_320.{ec_u_1, ec_u_2} R σ h m) r

@[reducible] noncomputable def ec33358_6113_1_327.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ motive (ec33358_6113_1_326.{ec_u_1, ec_u_2} R σ h r m)

@[reducible] noncomputable def ec33358_6113_1_328.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec33358_6113_1_327.{ec_u_1, ec_u_2} R σ h motive r m)

@[reducible] noncomputable def ec33358_6113_1_329.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_267.{ec_u_1, ec_u_2} R σ h (ec33358_6113_1_326.{ec_u_1, ec_u_2} R σ h r m)

@[reducible] noncomputable def ec33358_6113_1_330.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_257.{ec_u_2} σ h_1 fun (i : σ) ↦ ec33358_6113_1_328.{ec_u_1, ec_u_2} R σ h motive r m (motive (ec33358_6113_1_329.{ec_u_1, ec_u_2} R σ h r m (ec33358_6113_1_318.{ec_u_1, ec_u_2} R σ h i)))

@[reducible] noncomputable def ec33358_6113_1_331.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ @DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_312.{ec_u_1} R h) (ec33358_6113_1_312.{ec_u_1} R h) (ec33358_6113_1_310.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_311.{ec_u_1} R h) (ec33358_6113_1_315.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_314.{ec_u_1} R h) (ec33358_6113_1_319.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_312.{ec_u_1} R h) (ec33358_6113_1_312.{ec_u_1} R h) (ec33358_6113_1_311.{ec_u_1} R h) (ec33358_6113_1_315.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_314.{ec_u_1} R h) (ec33358_6113_1_319.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_310.{ec_u_1} R h)) (ec33358_6113_1_320.{ec_u_1, ec_u_2} R σ h m)

@[reducible] noncomputable def ec33358_6113_1_332.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_311.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_333.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_310.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_334.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_314.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_335.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_312.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_337.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_6113_1_317.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_6113_1_338.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_315.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_339.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (i : σ) ↦ ec33358_6113_1_313.{ec_u_2} σ h i

@[reducible] noncomputable def ec33358_6113_1_340.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_319.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_341.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_331.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_6113_1_342.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_320.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_6113_1_344.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_326.{ec_u_1, ec_u_2} R σ h r m

@[reducible] noncomputable def ec33358_6113_1_346.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_327.{ec_u_1, ec_u_2} R σ h motive r m

@[reducible] noncomputable def ec33358_6113_1_348 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_324 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec33358_6113_1_350 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_6113_1_348 token token_1 token_2 token_3 token_4 token_5 token_6)

@[reducible] noncomputable def ec33358_6113_1_351.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (i : σ) ↦ motive (ec33358_6113_1_329.{ec_u_1, ec_u_2} R σ h r m (ec33358_6113_1_318.{ec_u_1, ec_u_2} R σ h i))

@[reducible] noncomputable def ec33358_6113_1_352.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (i : σ) ↦ ec33358_6113_1_328.{ec_u_1, ec_u_2} R σ h motive r m (ec33358_6113_1_351.{ec_u_1, ec_u_2} R σ h motive r m i)

@[reducible] noncomputable def ec33358_6113_1_353.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_335.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_354.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_334.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_355.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_332.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_356.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_333.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_357.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_6113_1_337.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_6113_1_359.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_338.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_360.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_340.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_361.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (i : σ) ↦ ec33358_6113_1_339.{ec_u_2} σ h i

@[reducible] noncomputable def ec33358_6113_1_362.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_342.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_6113_1_363.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_341.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_6113_1_366.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_344.{ec_u_1, ec_u_2} R σ h r m

@[reducible] noncomputable def ec33358_6113_1_367.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_346.{ec_u_1, ec_u_2} R σ h motive r m

@[reducible] noncomputable def ec33358_6113_1_370.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (i : σ) ↦ ec33358_6113_1_351.{ec_u_1, ec_u_2} R σ h motive r m i

@[reducible] noncomputable def ec33358_6113_1_371 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_348 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec33358_6113_1_372 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_350 token token_1 token_2 token_3 token_4 token_5 token_6 token_7

@[reducible] noncomputable def ec33358_6113_1_374 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_6113_1_372 token token_1 token_2 token_3 token_4 token_5 token_6 token_7)

@[reducible] noncomputable def ec33358_6113_1_375.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_355.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_376.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_356.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_377.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_353.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_378.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_354.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_379.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_359.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_380.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (i : σ) ↦ ec33358_6113_1_361.{ec_u_2} σ h i

@[reducible] noncomputable def ec33358_6113_1_381.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_6113_1_357.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_6113_1_382.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_360.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_384.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_362.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_6113_1_385.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_363.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_6113_1_388.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_366.{ec_u_1, ec_u_2} R σ h r m

@[reducible] noncomputable def ec33358_6113_1_389.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (r : R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) ↦ ec33358_6113_1_367.{ec_u_1, ec_u_2} R σ h motive r m

@[reducible] noncomputable def ec33358_6113_1_393 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_372 token token_1 token_2 token_3 token_4 token_5 token_6 token_7

@[reducible] noncomputable def ec33358_6113_1_394 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 token_8 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_6113_1_374 token token_1 token_2 token_3 token_4 token_5 token_6 token_7 token_8

universe u_3

@[reducible] noncomputable def ec33358_9152_1_0 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_9152_1_1 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_9152_1_2 :
    Zero.{0} Nat :=
  @AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))

@[reducible] noncomputable def ec33358_9152_1_11.{ec_u_1, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} R) fun [inst : Semiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (M : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} M) fun [inst_1 : AddCommMonoid.{ec_u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@Module.{ec_u_1, ec_u_1} R M inst inst_1) fun [inst_3 : @Module.{ec_u_1, ec_u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (S : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} S) fun [inst_4 : Semiring.{ec_u_1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_3) + 2} (Type (max ec_u_1 ec_u_3)) fun (N : Type (max ec_u_1 ec_u_3)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_3) + 1} (AddCommMonoid.{max ec_u_1 ec_u_3} N) fun [inst_5 : AddCommMonoid.{max ec_u_1 ec_u_3} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_3) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_3) + 1} N) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_3) + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_3) + 1)} (@Module.{ec_u_1, max ec_u_1 ec_u_3} S N inst_4 inst_5) fun [inst_7 : @Module.{ec_u_1, max ec_u_1 ec_u_3} S N inst_4 inst_5] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) fun (σ : @RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_3) + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 inst_2 inst_6 σ) fun (f : @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_3) + 1)} (M → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, max ec_u_1 ec_u_3} M (fun (a : M) ↦ N) inst_2 fun (x : M) ↦ inst_6) (@DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_3) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_3) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) M (fun (x : M) ↦ N) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 σ) f)

@[reducible] noncomputable def ec33358_9152_1_28.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_9152_1_29.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_30.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_9152_1_31.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Algebra.id.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_32.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_3} R R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @MvPolynomial.monomial.{ec_u_1, ec_u_3} R τ h

@[reducible] noncomputable def ec33358_9152_1_33.{ec_u_2} :
    (σ : Type ec_u_2) → AddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_9152_1_34.{ec_u_3} :
    (τ : Type ec_u_3) → AddMonoid.{ec_u_3} (@Finsupp.{ec_u_3, 0} τ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (τ : Type ec_u_3) ↦ @Finsupp.instAddMonoid.{ec_u_3, 0} τ Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_9152_1_35.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_9152_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toModule.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_9152_1_36.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_9152_1_37.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → {β : @MvPolynomial.{ec_u_3, ec_u_1} τ R h → Type (max ec_u_1 ec_u_3)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_3) + 1} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) → ((x : @MvPolynomial.{ec_u_3, ec_u_1} τ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_3) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_3) + 1} ((x : @MvPolynomial.{ec_u_3, ec_u_1} τ R h) → β x) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_3) + 1, max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h)

@[reducible] noncomputable def ec33358_9152_1_39.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) → @Finsupp.{ec_u_3, 0} τ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) :=
  fun (σ : Type ec_u_2) (τ : Type ec_u_3) (f : σ → τ) ↦ @Finsupp.mapDomain.{ec_u_2, ec_u_3, 0} σ τ Nat Nat.instAddCommMonoid f

@[reducible] noncomputable def ec33358_9152_1_40.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_3} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_3, 0} τ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_3} R R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_3, 0} τ Nat Nat.instAddMonoid)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) ↦ @MvPolynomial.rename.{ec_u_2, ec_u_3, ec_u_1} σ τ R h f

@[reducible] noncomputable def ec33358_9152_1_42.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_9152_1_43.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → AddCommMonoid.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_9152_1_44.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → AddMonoid.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AddMonoidAlgebra.instAddMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_9152_1_45.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_9152_1_48.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (τ : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ → (σ → τ) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (τ : Type ec_u_3) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ) (f : σ → τ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_2 + 1) (ec_u_3 + 1)} (σ → τ) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_3} σ (fun (a : σ) ↦ τ) h fun (x : σ) ↦ h_1) f

@[reducible] noncomputable def ec33358_9152_1_49.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonUnitalNonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.nonUnitalNonAssocSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (@Finsupp.instAdd.{ec_u_2, 0} σ Nat ec33358_9152_1_1)

@[reducible] noncomputable def ec33358_9152_1_50.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_33.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_9152_1_51.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_34.{ec_u_3} τ)

@[reducible] noncomputable def ec33358_9152_1_52.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → NonUnitalNonAssocSemiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AddMonoidAlgebra.nonUnitalNonAssocSemiring.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (@Finsupp.instAdd.{ec_u_3, 0} τ Nat ec33358_9152_1_1)

@[reducible] noncomputable def ec33358_9152_1_53.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (@Finsupp.instAddZeroClass.{ec_u_2, 0} σ Nat ec33358_9152_1_1)

@[reducible] noncomputable def ec33358_9152_1_54.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → NonAssocSemiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (@Finsupp.instAddZeroClass.{ec_u_3, 0} τ Nat ec33358_9152_1_1)

@[reducible] noncomputable def ec33358_9152_1_57.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_33.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) h (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_31.{ec_u_1} R h) (ec33358_9152_1_33.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_9152_1_58.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @Algebra.{ec_u_1, max ec_u_3 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_34.{ec_u_3} τ)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_3} R R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) h (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_31.{ec_u_1} R h) (ec33358_9152_1_34.{ec_u_3} τ)

@[reducible] noncomputable def ec33358_9152_1_59.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) (ec33358_9152_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_35.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_9152_1_60.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @Module.{ec_u_1, max ec_u_3 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) (ec33358_9152_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_3} R R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_35.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_9152_1_61.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → Add.{max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AddSemigroup.toAdd.{max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@AddMonoid.toAddSemigroup.{max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (ec33358_9152_1_44.{ec_u_1, ec_u_3} R h τ))

@[reducible] noncomputable def ec33358_9152_1_64.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → Zero.{max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AddZero.toZero.{max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@AddZeroClass.toAddZero.{max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@AddMonoid.toAddZeroClass.{max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (ec33358_9152_1_44.{ec_u_1, ec_u_3} R h τ)))

@[reducible] noncomputable def ec33358_9152_1_66.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → FunLike.{max ((max ec_u_1 ec_u_3) + 1) ((max ec_u_1 ec_u_2) + 1), (max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_3) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_3} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) h (ec33358_9152_1_50.{ec_u_1, ec_u_2} R σ h) (ec33358_9152_1_51.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_57.{ec_u_1, ec_u_2} R σ h) (ec33358_9152_1_58.{ec_u_1, ec_u_3} R h τ)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @AlgHom.funLike.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_3} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) h (ec33358_9152_1_50.{ec_u_1, ec_u_2} R σ h) (ec33358_9152_1_51.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_57.{ec_u_1, ec_u_2} R σ h) (ec33358_9152_1_58.{ec_u_1, ec_u_3} R h τ)

@[reducible] noncomputable def ec33358_9152_1_69.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_42.{ec_u_1} R h) R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (ec33358_9152_1_36.{ec_u_1} R h) (ec33358_9152_1_43.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_35.{ec_u_1} R h) (ec33358_9152_1_60.{ec_u_1, ec_u_3} R h τ) → R → @MvPolynomial.{ec_u_3, ec_u_1} τ R h :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @DFunLike.coe.{max (ec_u_3 + 1) (ec_u_1 + 1), ec_u_1 + 1, max (ec_u_3 + 1) (ec_u_1 + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_42.{ec_u_1} R h) R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (ec33358_9152_1_36.{ec_u_1} R h) (ec33358_9152_1_43.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_35.{ec_u_1} R h) (ec33358_9152_1_60.{ec_u_1, ec_u_3} R h τ)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_3 ec_u_1} R R R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_36.{ec_u_1} R h) (ec33358_9152_1_43.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_35.{ec_u_1} R h) (ec33358_9152_1_60.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_42.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_9152_1_71.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_3, ec_u_1} τ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) ↦ @DFunLike.coe.{max ((max ec_u_1 ec_u_2) + 1) ((max ec_u_1 ec_u_3) + 1), (max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_3) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_3} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) h (ec33358_9152_1_50.{ec_u_1, ec_u_2} R σ h) (ec33358_9152_1_51.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_57.{ec_u_1, ec_u_2} R σ h) (ec33358_9152_1_58.{ec_u_1, ec_u_3} R h τ)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (fun (x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ @MvPolynomial.{ec_u_3, ec_u_1} τ R h) (ec33358_9152_1_66.{ec_u_1, ec_u_2, ec_u_3} R σ h τ) (ec33358_9152_1_40.{ec_u_1, ec_u_2, ec_u_3} R σ h τ f)

@[reducible] noncomputable def ec33358_9152_1_78.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_36.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_79.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_42.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_81.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_9152_1_28.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_82.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_9152_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_35.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_83.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_9152_1_30.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_84 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_9152_1_86.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_29.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_88.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonUnitalNonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_49.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_89.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @Module.{ec_u_1, max ec_u_3 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) (ec33358_9152_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_60.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_90 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_9152_1_84 token)

@[reducible] noncomputable def ec33358_9152_1_91.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_33.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_57.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_92.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → Zero.{max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_64.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_94.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → AddCommMonoid.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_43.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_95.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → NonUnitalNonAssocSemiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_52.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_96.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) → @Finsupp.{ec_u_3, 0} τ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) :=
  fun (σ : Type ec_u_2) (τ : Type ec_u_3) (f : σ → τ) ↦ ec33358_9152_1_39.{ec_u_2, ec_u_3} σ τ f

@[reducible] noncomputable def ec33358_9152_1_97.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → {β : @MvPolynomial.{ec_u_3, ec_u_1} τ R h → Type (max ec_u_1 ec_u_3)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_3) + 1} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) → ((x : @MvPolynomial.{ec_u_3, ec_u_1} τ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_3) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_3) + 1} ((x : @MvPolynomial.{ec_u_3, ec_u_1} τ R h) → β x) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ @ec33358_9152_1_37.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_98.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_45.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_99.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → Add.{max ec_u_1 ec_u_3} (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_61.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_100.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) (ec33358_9152_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_59.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_101.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_53.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_102.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @Algebra.{ec_u_1, max ec_u_3 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_34.{ec_u_3} τ)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_58.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_103.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_50.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_105.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → NonAssocSemiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_54.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_106.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_3} R R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_32.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_107.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_51.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_108.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_29.{ec_u_1} R h) (ec33358_9152_1_42.{ec_u_1} R h) R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (ec33358_9152_1_36.{ec_u_1} R h) (ec33358_9152_1_43.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_35.{ec_u_1} R h) (ec33358_9152_1_60.{ec_u_1, ec_u_3} R h τ) → R → @MvPolynomial.{ec_u_3, ec_u_1} τ R h :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_69.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_110.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → FunLike.{max ((max ec_u_1 ec_u_3) + 1) ((max ec_u_1 ec_u_2) + 1), (max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_3) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_3} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) h (ec33358_9152_1_50.{ec_u_1, ec_u_2} R σ h) (ec33358_9152_1_51.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_57.{ec_u_1, ec_u_2} R σ h) (ec33358_9152_1_58.{ec_u_1, ec_u_3} R h τ)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_66.{ec_u_1, ec_u_2, ec_u_3} R σ h τ

@[reducible] noncomputable def ec33358_9152_1_111.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_3} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_3, 0} τ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_3} R R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_3, 0} τ Nat Nat.instAddMonoid)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) ↦ ec33358_9152_1_40.{ec_u_1, ec_u_2, ec_u_3} R σ h τ f

@[reducible] noncomputable def ec33358_9152_1_112.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_3, ec_u_1} τ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) ↦ ec33358_9152_1_71.{ec_u_1, ec_u_2, ec_u_3} R σ h τ f

@[reducible] noncomputable def ec33358_9152_1_114.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (τ : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ → (σ → τ) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (τ : Type ec_u_3) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ) (f : σ → τ) ↦ ec33358_9152_1_48.{ec_u_2, ec_u_3} σ h τ h_1 f

@[reducible] noncomputable def ec33358_9152_1_125.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_86.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_126.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_78.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_127.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_79.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_128.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_9152_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_82.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_129.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_98.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_130.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) (ec33358_9152_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_100.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_134.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_9152_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_128.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_135.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_126.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_136.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_125.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_137.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_127.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_138.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) (ec33358_9152_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_130.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_139.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_129.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_9152_1_140.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_86.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_141.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_9152_1_83.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_142.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_78.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_145.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_9152_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_82.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_146.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_79.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_147.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) → @Finsupp.{ec_u_3, 0} τ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) :=
  fun (σ : Type ec_u_2) (τ : Type ec_u_3) (f : σ → τ) ↦ ec33358_9152_1_96.{ec_u_2, ec_u_3} σ τ f

@[reducible] noncomputable def ec33358_9152_1_149.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → AddCommMonoid.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_94.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_150.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @Module.{ec_u_1, max ec_u_3 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) (ec33358_9152_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_89.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_151.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0 → @Finsupp.{ec_u_3, 0} τ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) :=
  fun (σ : Type ec_u_2) (τ : Type ec_u_3) (f : σ → τ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) ↦ ec33358_9152_1_147.{ec_u_2, ec_u_3} σ τ f m

@[reducible] noncomputable def ec33358_9152_1_152.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (τ : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ → (σ → τ) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (τ : Type ec_u_3) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ) (f : σ → τ) ↦ ec33358_9152_1_114.{ec_u_2, ec_u_3} σ h τ h_1 f

@[reducible] noncomputable def ec33358_9152_1_156.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_3} R R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) ↦ ec33358_9152_1_106.{ec_u_1, ec_u_3} R h τ (ec33358_9152_1_151.{ec_u_2, ec_u_3} σ τ f m)

@[reducible] noncomputable def ec33358_9152_1_158.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0 → R → @MvPolynomial.{ec_u_3, ec_u_1} τ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) ↦ @DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_3) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_3) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R (ec33358_9152_1_140.{ec_u_1} R h) (ec33358_9152_1_140.{ec_u_1} R h) (ec33358_9152_1_146.{ec_u_1} R h) R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (ec33358_9152_1_142.{ec_u_1} R h) (ec33358_9152_1_149.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_145.{ec_u_1} R h) (ec33358_9152_1_150.{ec_u_1, ec_u_3} R h τ)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (ec33358_9152_1_140.{ec_u_1} R h) (ec33358_9152_1_140.{ec_u_1} R h) (ec33358_9152_1_142.{ec_u_1} R h) (ec33358_9152_1_149.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_145.{ec_u_1} R h) (ec33358_9152_1_150.{ec_u_1, ec_u_3} R h τ) (ec33358_9152_1_146.{ec_u_1} R h)) (ec33358_9152_1_156.{ec_u_1, ec_u_2, ec_u_3} R σ h τ f m)

@[reducible] noncomputable def ec33358_9152_1_159.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_9152_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_145.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_160.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_142.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_161.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_146.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_162.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_140.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_164 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_9152_1_90 token token_1

@[reducible] noncomputable def ec33358_9152_1_167.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_9152_1_141.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_9152_1_168.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @Module.{ec_u_1, max ec_u_3 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) (ec33358_9152_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_150.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_169 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_9152_1_164 token token_1)

@[reducible] noncomputable def ec33358_9152_1_170.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → AddCommMonoid.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_149.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_171.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0 → @Finsupp.{ec_u_3, 0} τ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) :=
  fun (σ : Type ec_u_2) (τ : Type ec_u_3) (f : σ → τ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) ↦ ec33358_9152_1_151.{ec_u_2, ec_u_3} σ τ f m

@[reducible] noncomputable def ec33358_9152_1_173.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (τ : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ → (σ → τ) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (τ : Type ec_u_3) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ) (f : σ → τ) ↦ ec33358_9152_1_152.{ec_u_2, ec_u_3} σ h τ h_1 f

@[reducible] noncomputable def ec33358_9152_1_175.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_3} R R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) ↦ ec33358_9152_1_156.{ec_u_1, ec_u_2, ec_u_3} R σ h τ f m

@[reducible] noncomputable def ec33358_9152_1_176.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0 → R → @MvPolynomial.{ec_u_3, ec_u_1} τ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) ↦ ec33358_9152_1_158.{ec_u_1, ec_u_2, ec_u_3} R σ h τ f m

@[reducible] noncomputable def ec33358_9152_1_179.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_161.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_181.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_160.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_182 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_9152_1_164 token token_1

@[reducible] noncomputable def ec33358_9152_1_183.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_9152_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_159.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_184.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_9152_1_162.{ec_u_1} R h

@[reducible] noncomputable def ec33358_9152_1_186 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_9152_1_169 token token_1 token_2

@[reducible] noncomputable def ec33358_9152_1_187.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → @Module.{ec_u_1, max ec_u_3 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) (ec33358_9152_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_168.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_188.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → AddCommMonoid.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat ec33358_9152_1_0) (ec33358_9152_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) ↦ ec33358_9152_1_170.{ec_u_1, ec_u_3} R h τ

@[reducible] noncomputable def ec33358_9152_1_189.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_9152_1_167.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_9152_1_191.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0 → @Finsupp.{ec_u_3, 0} τ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) :=
  fun (σ : Type ec_u_2) (τ : Type ec_u_3) (f : σ → τ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) ↦ ec33358_9152_1_171.{ec_u_2, ec_u_3} σ τ f m

@[reducible] noncomputable def ec33358_9152_1_193.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (τ : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ → (σ → τ) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (τ : Type ec_u_3) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} τ) (f : σ → τ) ↦ ec33358_9152_1_173.{ec_u_2, ec_u_3} σ h τ h_1 f

@[reducible] noncomputable def ec33358_9152_1_194.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_3} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_3, ec_u_1} τ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_3} R R (@Finsupp.{ec_u_3, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) ↦ ec33358_9152_1_175.{ec_u_1, ec_u_2, ec_u_3} R σ h τ f m

@[reducible] noncomputable def ec33358_9152_1_195.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (τ : Type ec_u_3) → (σ → τ) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0 → R → @MvPolynomial.{ec_u_3, ec_u_1} τ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (τ : Type ec_u_3) (f : σ → τ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_9152_1_0) ↦ ec33358_9152_1_176.{ec_u_1, ec_u_2, ec_u_3} R σ h τ f m

universe u_4

@[reducible] noncomputable def ec33358_10026_1_0 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_10026_1_1 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_10026_1_2 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)

@[reducible] noncomputable def ec33358_10026_1_3 :
    Zero.{0} Nat :=
  @AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_10026_1_2)

@[reducible] noncomputable def ec33358_10026_1_8.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} R) fun [inst : Semiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (M : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} M) fun [inst_1 : AddCommMonoid.{ec_u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@Module.{ec_u_1, ec_u_1} R M inst inst_1) fun [inst_3 : @Module.{ec_u_1, ec_u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (S : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} S) fun [inst_4 : Semiring.{ec_u_1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (N : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (AddCommMonoid.{max ec_u_1 ec_u_2} N) fun [inst_5 : AddCommMonoid.{max ec_u_1 ec_u_2} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5) fun [inst_7 : @Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) fun (σ : @RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 inst_2 inst_6 σ) fun (f : @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (M → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, max ec_u_1 ec_u_2} M (fun (a : M) ↦ N) inst_2 fun (x : M) ↦ inst_6) (@DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) M (fun (x : M) ↦ N) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 σ) f)

@[reducible] noncomputable def ec33358_10026_1_29.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_30.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_10026_1_31.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_10026_1_32.{ec_u_2} :
    (σ : Type ec_u_2) → (inst : AddZeroClass.{0} Nat) → Add.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat inst))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAdd.{ec_u_2, 0} σ Nat

@[reducible] noncomputable def ec33358_10026_1_33.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.monomial.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_34.{ec_u_2} :
    (σ : Type ec_u_2) → Add.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_10026_1_1))) :=
  fun (σ : Type ec_u_2) ↦ ec33358_10026_1_32.{ec_u_2} σ ec33358_10026_1_1

@[reducible] noncomputable def ec33358_10026_1_35.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_10026_1_36.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_10026_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toModule.{ec_u_1} R (ec33358_10026_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_10026_1_37.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_10026_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_10026_1_38.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_10026_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_10026_1_40.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_10026_1_38.{ec_u_1} R h) (ec33358_10026_1_38.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @RingHom.id.{ec_u_1} R (ec33358_10026_1_38.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_10026_1_41.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_10026_1_42.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_10026_1_48.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)

@[reducible] noncomputable def ec33358_10026_1_49.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Mul.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instMul.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_34.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_10026_1_51.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @OfNat.ofNat.{ec_u_1} R (nat_lit 1) (@One.toOfNat1.{ec_u_1} R (@AddMonoidWithOne.toOne.{ec_u_1} R (@AddCommMonoidWithOne.toAddMonoidWithOne.{ec_u_1} R (@NonAssocSemiring.toAddCommMonoidWithOne.{ec_u_1} R (ec33358_10026_1_38.{ec_u_1} R h)))))

@[reducible] noncomputable def ec33358_10026_1_52.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → HMul.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @instHMul.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_49.{ec_u_1, ec_u_2} R σ h)

end OAI.NumberTheory.Transcendence.Effective.Mv
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HeightReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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
theorem ec31920_2212_1_170.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1)))), @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) u) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_150.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_189.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1)))), @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) u) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_170.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_210.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1)))), @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) u) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_189.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_222 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)), @OAI.NumberTheory.Transcendence.LineBundle.Generates.{0} Y (Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) L fun (i : Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) ↦ @OAI.NumberTheory.Vojta.Comparison.raw Y L (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) e (@Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))))))) (@OAI.NumberTheory.EffectiveVojta.Generator.s Y G i) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) ↦ ec31920_2212_1_200 Y G L e

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_227.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_207.{ec_u} C F M Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_232.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1)))), @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) u) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_210.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_249 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)), @OAI.NumberTheory.Transcendence.LineBundle.Generates.{0} Y (Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) L fun (i : Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) ↦ @OAI.NumberTheory.Vojta.Comparison.raw Y L (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) e (@Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))))))) (@OAI.NumberTheory.EffectiveVojta.Generator.s Y G i) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) ↦ ec31920_2212_1_222 Y G L e

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_253.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_227.{ec_u} C F M Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_260.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1)))), @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) u) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_232.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_271 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)), @OAI.NumberTheory.Transcendence.LineBundle.Generates.{0} Y (Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) L fun (i : Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) ↦ @OAI.NumberTheory.Vojta.Comparison.raw Y L (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) e (@Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))))))) (@OAI.NumberTheory.EffectiveVojta.Generator.s Y G i) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) ↦ ec31920_2212_1_249 Y G L e

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_277.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)), @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) u) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) ↦ ec31920_2212_1_260.{ec_u} C F ec_h0 ec_h1 M inst inst_1 u

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_283.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) (ec31920_2212_1_281.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u)) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_281.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) ↦ @ec31920_2212_1_253.{ec_u} C F M Y G (ec31920_2212_1_281.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_295 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)), @OAI.NumberTheory.Transcendence.LineBundle.Generates.{0} Y (Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) L fun (i : Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G)) ↦ @OAI.NumberTheory.Vojta.Comparison.raw Y L (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) e (@Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))))))) (@OAI.NumberTheory.EffectiveVojta.Generator.s Y G i) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) ↦ ec31920_2212_1_271 Y G L e

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_305.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)), @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) u) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) ↦ ec31920_2212_1_277.{ec_u} C F ec_h0 ec_h1 M inst inst_1 u

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_308.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) (ec31920_2212_1_281.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u)) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_281.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) ↦ @ec31920_2212_1_283.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_326.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) (ec31920_2212_1_281.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u)) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_281.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) ↦ @ec31920_2212_1_308.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_342.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) (ec31920_2212_1_281.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u)) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_281.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) (L : AlgebraicGeometry.Scheme.Line Y) (e : @CategoryTheory.Iso.{0, 1} (AlgebraicGeometry.Scheme.Modules.{0} Y) (@AlgebraicGeometry.Scheme.Modules.instCategory.{0} Y) (ec31920_2212_1_157 Y G) (@OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf Y L)) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) ↦ @ec31920_2212_1_326.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y G y L e u

end OAI.NumberTheory.EffectiveVojta.HeightReading
end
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
@[reducible] noncomputable def ec27162_8072_1_5350 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_5054 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


