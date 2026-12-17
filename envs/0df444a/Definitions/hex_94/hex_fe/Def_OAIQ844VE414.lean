-- Prove2me | Definitions.hex_94.hex_fe.Def_OAIQ844VE414
-- name    : OAIQ844VE414
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T23:00:07.068188+00:00
-- url     : https://prove2.me/theorems/94fe772e-86f4-5726-950b-0d0d3ec8ca05
-- title:
--   Definitions bundle OAIQ844VE414 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 236 declarations of OpenAI's Lean: 197 definitions and 39 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.adjust`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_5527_1_385`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_5527_1_386`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_5527_1_387`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_5527_1_389`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_0`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_1`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_100`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_101`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_102`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_103`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_104`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_105`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_106`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_107`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_108`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_109`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_110`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_111`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_112`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_113`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_114`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_115`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_116`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_117`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_118`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_119`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_12`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_120`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_121`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_122`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_123`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_124`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_125`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_126`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_127`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_128`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_129`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_13`, `OAI.NumberTheory.EffectiveVojta.ContactReading.ec99355_6761_1_130` and 157 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ContactReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ContactReading/Transfer.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE407`, `OAIQ844VE408`, `OAIQ844VE409` and `OAIQ844VE410` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE422`, `OAIQ844VE423`, `OAIQ844VE424` and `OAIQ844VE426`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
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
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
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
import Mathlib.Algebra.MvPolynomial.Funext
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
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
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Limits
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
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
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
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.WithBotTop
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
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
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_c8.hex_40.Def_OAIQ844VE407
import Definitions.hex_99.hex_9f.Def_OAIQ844VE408
import Definitions.hex_13.hex_c9.Def_OAIQ844VE409
import Definitions.hex_e2.hex_61.Def_OAIQ844VE410

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ContactReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring contact costs

Transfer of the formula for `ContactReading` gives an internal cost
bound. For quoted data and a tuple of externally finite length, the
external contact test implies the internal condition. If an extension
to the valuation ring specializes into the divisor, the test succeeds.
These implications give `Geometry.ContactCost` at the external point.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.EffectiveVojta.ContactReading

open ManySortedModel

universe u
variable {C : Type u} {M : ManySortedModel C}
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]

namespace Internal

variable (v : M.Place F)

variable (F)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def adjust : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] {proj : Bool} {ys zs : List (M.ty F)},
      ContactCode.Adjust proj ys zs → Adjust (M.quote proj) (M.list ys) (M.list zs) := by
  exact (by rename_i ec_h0 ec_h1; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C F F)) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F f) l))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F ec_h0 ec_h1] {proj : Bool} {ys zs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Adjust C M F ec_h0
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.map_list C F F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) l x)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C F F)) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F
    (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F f) l))) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F ec_h0 ec_h1] {proj : Bool} {ys zs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Adjust C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.mem_list C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (b : Bool), Iff (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M)) (@Eq Bool b Bool.true)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) l x)) → (∀ (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C F F)) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F f) l))) → ∀
    [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F ec_h0 ec_h1] {proj : Bool} {ys zs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Adjust C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)) (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.bool C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ (b : Bool), Iff (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M b)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M)) (@Eq Bool b Bool.true)) → (∀ (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) l x)) → (∀ (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C F F)) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F f) l))) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F ec_h0 ec_h1] {proj : Bool} {ys zs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Adjust C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (hb : ∀ (b : Bool), Iff (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M)) (@Eq Bool b Bool.true)) (mem : ∀ (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l))
    (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) l x)) (map : ∀ (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C F F)) (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F f (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F f) l))) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F ec_h0 ec_h1] {proj : Bool} {ys zs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)} (h : @OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs) ↦ @And.intro
    (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M) → @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M F fun (c : C) ↦ @MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))))))) (And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F
    (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)))) (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M) → @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)) (fun (hp : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M)) ↦ @Exists.casesOn (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1))))))))))
    (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (fun (x : @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F))
    (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M F fun (c : C) ↦ @MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))))))) (And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)))) (@Eq.mp (@ite Prop (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun
    (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1))))))))))))
    (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys)) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (@congrArg Prop Prop (@ite Prop (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys)) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1))))))))))
    (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (fun (_a : Prop) ↦ _a) (@if_pos (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@Iff.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M)) (@Eq Bool proj Bool.true) (hb proj) hp) Prop (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a
    (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys)))
    (@Eq.mp (@OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs) (@ite Prop (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys)) (@congrArg Prop Prop (@OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs) (@ite Prop (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys)) (fun (_a : Prop) ↦ _a) (@OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust.eq_1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs)) h)) fun
    (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (h : And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) ↦ @And.casesOn
    (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))
    (fun (x : And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) ↦ @Exists
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M F fun (c : C) ↦ @MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))))))) (And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun
    (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)))) h fun (ha : @Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (right : And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1))))))))))) ↦ @And.casesOn (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (fun (x : And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1))))))))))) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M F fun (c : C) ↦ @MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))))))) (And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)))) right fun (e : @Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (h1 : @Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) ↦ @Exists.intro (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M F fun (c : C) ↦ @MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))))))) (And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)
    (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)))) a (@And.intro (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M F fun (c : C) ↦ @MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))))))) (And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F
    (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs))) ha (@And.intro (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@AddGroupWithOne.toAddMonoidWithOne
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a)) ys))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F
    (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a)) ys)))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmap C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a)) ys)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) _a) (map (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a) ys))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a)) ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a)) ys))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a)) ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F
    (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a)) ys)))) (@congrArg (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) Prop zs
    (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys) (fun (_a : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M F F (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times C M F ec_h0 a)) ys))) e)) (@Eq.refl (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys))))) (@Iff.mpr (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem C M F (@OfNat.ofNat
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F zs)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)
    (ec_h0 c))))))))) (mem (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy C M F fun (c : C) ↦ @AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))))))) zs) h1)))) fun (hp : @Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M)) ↦ @congrArg (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C F)) zs ys (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F) (@Eq.mp (@ite Prop (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun
    (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1))))))))))))
    (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys)) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys) (@congrArg Prop Prop (@ite Prop (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys)) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys) (fun (_a : Prop) ↦ _a) (@if_neg (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@mt (@Eq Bool proj Bool.true) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M)) (@Iff.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote C Bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote C Bool Primcodable.bool (@instNonemptyOfInhabited Bool instInhabitedBool) OAI.NumberTheory.EffectiveVojta.instNamedBool M proj)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.boolTrue C M)) (@Eq Bool proj Bool.true) (hb proj)) hp) Prop (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys))) (@Eq.mp (@OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs) (@ite Prop (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F))
    (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))))) (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys)) (@congrArg Prop Prop (@OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs) (@ite Prop (@Eq Bool proj Bool.true) (instDecidableEqBool proj Bool.true) (@Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) fun (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ And
    (@Ne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) a (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))))) (And (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@List.map (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) ↦ @HMul.hMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instHMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@instDistribOfSemiring
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)))))))) a x) ys)) (@Membership.mem (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (@List.instMembership (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1))))))))))))
    (@Eq (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) zs ys)) (fun (_a : Prop) ↦ _a) (@OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust.eq_1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F ec_h0 ec_h1 inst_1)) proj ys zs)) h)))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_5527_1_385.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Integral (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) ys → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Integral.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_382.{ec_u} C F M ys)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {proj : Bool} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {b : OAI.NumberTheory.EffectiveVojta.Poly}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Check (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec99355_5527_1_383.{ec_u} C F M inst ec_h0 (ec99355_5527_1_384.{ec_u} C F ec_h0 ec_h1 M inst_1)) proj β (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) zs b → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Check.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_18.{ec_u} C M proj) β (ec99355_5527_1_382.{ec_u} C F M zs) (ec99355_5527_1_44.{ec_u} C M b)) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff} {proj : Bool} {ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Test (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec99355_5527_1_383.{ec_u} C F M inst ec_h0 (ec99355_5527_1_384.{ec_u} C F ec_h0 ec_h1 M inst_1)) (ec99355_5527_1_21 gs (ec99355_5527_1_16 proj ps)) β xs (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Test.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_36.{ec_u} C M gs) (ec99355_5527_1_18.{ec_u} C M proj) (ec99355_5527_1_66.{ec_u} C M ps) β (ec99355_5527_1_382.{ec_u} C F M xs) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {proj : Bool} {ys zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Adjust (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)) proj ys zs → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Adjust.{ec_u} C M F ec_h0 (ec99355_5527_1_18.{ec_u} C M proj) (ec99355_5527_1_381.{ec_u} C F M ys) (ec99355_5527_1_381.{ec_u} C F M zs)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Integral (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) ys → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Integral.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_382.{ec_u} C F M ys)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {proj : Bool} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {b : OAI.NumberTheory.EffectiveVojta.Poly}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Check (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec99355_5527_1_383.{ec_u} C F M inst ec_h0 (ec99355_5527_1_384.{ec_u} C F ec_h0 ec_h1 M inst_1)) proj β (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) zs b → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Check.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_18.{ec_u} C M proj) β (ec99355_5527_1_382.{ec_u} C F M zs) (ec99355_5527_1_44.{ec_u} C M b)) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff} {proj : Bool} {ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Test (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec99355_5527_1_383.{ec_u} C F M inst ec_h0 (ec99355_5527_1_384.{ec_u} C F ec_h0 ec_h1 M inst_1)) (ec99355_5527_1_21 gs (ec99355_5527_1_16 proj ps)) β xs (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Test.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_36.{ec_u} C M gs) (ec99355_5527_1_18.{ec_u} C M proj) (ec99355_5527_1_66.{ec_u} C M ps) β (ec99355_5527_1_382.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.adjust.{ec_u} C F ec_h0 ec_h1) (ec99355_5527_1_380.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_5527_1_386.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_5527_1_387.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F inst → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_5527_1_388.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_5527_1_389.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {proj : Bool} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {b : OAI.NumberTheory.EffectiveVojta.Poly}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Check (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec99355_5527_1_387.{ec_u} C F M inst ec_h0 (ec99355_5527_1_388.{ec_u} C F ec_h0 ec_h1 M inst_1)) proj β (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) zs b → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Check.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_18.{ec_u} C M proj) β (ec99355_5527_1_386.{ec_u} C F M zs) (ec99355_5527_1_44.{ec_u} C M b)) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff} {proj : Bool} {ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Test (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec99355_5527_1_387.{ec_u} C F M inst ec_h0 (ec99355_5527_1_388.{ec_u} C F ec_h0 ec_h1 M inst_1)) (ec99355_5527_1_21 gs (ec99355_5527_1_16 proj ps)) β xs (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Test.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_36.{ec_u} C M gs) (ec99355_5527_1_18.{ec_u} C M proj) (ec99355_5527_1_66.{ec_u} C M ps) β (ec99355_5527_1_386.{ec_u} C F M xs) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Integral (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) ys → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Integral.{ec_u} C M F ec_h0 ec_h1 v (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F ys)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {proj : Bool} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {b : OAI.NumberTheory.EffectiveVojta.Poly}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Check (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec99355_5527_1_387.{ec_u} C F M inst ec_h0 (ec99355_5527_1_388.{ec_u} C F ec_h0 ec_h1 M inst_1)) proj β (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) zs b → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Check.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_18.{ec_u} C M proj) β (ec99355_5527_1_386.{ec_u} C F M zs) (ec99355_5527_1_44.{ec_u} C M b)) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] (v : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1) {gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff} {proj : Bool} {ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)}, @OAI.NumberTheory.EffectiveVojta.ContactCode.Test (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec99355_5527_1_387.{ec_u} C F M inst ec_h0 (ec99355_5527_1_388.{ec_u} C F ec_h0 ec_h1 M inst_1)) (ec99355_5527_1_21 gs (ec99355_5527_1_16 proj ps)) β xs (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole.{ec_u} C M F ec_h0 ec_h1 v) → @OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Test.{ec_u} C M F ec_h0 ec_h1 v (ec99355_5527_1_36.{ec_u} C M gs) (ec99355_5527_1_18.{ec_u} C M proj) (ec99355_5527_1_66.{ec_u} C M ps) β (ec99355_5527_1_386.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.integral.{ec_u} C F ec_h0 ec_h1) (ec99355_5527_1_385.{ec_u} C F ec_h0 ec_h1)

end Internal

variable (F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_0 :
    {β : Type} → Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) → Primcodable.{0} β → Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) β) :=
  @Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_1 :
    {β : Type} → Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Primcodable.{0} β → Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_2 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_3 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_4 :
    {β : Type} → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) → OAI.NumberTheory.EffectiveVojta.Named β → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) β) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_5 :
    {β : Type} → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named β → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_6 :
    {β : Type} → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → β → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) β :=
  @Prod.mk.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_7 :
    Nonempty.{1} Int :=
  @instNonemptyOfInhabited.{1} Int Int.instInhabited

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_8 :
    Nonempty.{1} Bool :=
  @instNonemptyOfInhabited.{1} Bool instInhabitedBool

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_9.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_10 :
    ∀ {β : Type}, Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) → Nonempty.{1} β → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) β) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_11 :
    ∀ {β : Type}, Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} β → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_12 :
    Primcodable.{0} Nat :=
  @Primcodable.ofDenumerable.{0} Nat Denumerable.nat

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_13 :
    Primcodable.{0} Int :=
  @Primcodable.ofDenumerable.{0} Int Denumerable.int

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_14.{ec_u} :
    (C : Type ec_u) → (β : Type) → (inst : Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → (inst_1 : Primcodable.{0} β) → (inst_2 : Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → (inst_3 : Nonempty.{1} β) → (inst_4 : OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → (inst_5 : OAI.NumberTheory.EffectiveVojta.Named β) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) inst inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C β inst_1 inst_3 inst_5 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) (@Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β inst inst_1) (@instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β inst_4 inst_5) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_15 :
    Bool → List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece → Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) :=
  @Prod.mk.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_16.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.cost.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_17 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Int Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_18 :
    Primcodable.{0} (List.{0} Nat) :=
  @Primcodable.list.{0} Nat ec99355_6761_1_12

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_19 :
    List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) :=
  @ec99355_6761_1_6 (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_20 :
    Nonempty.{1} (List.{0} Nat) :=
  @instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec99355_6761_1_3

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_21 :
    Bool → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @Prod.mk.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_22 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec99355_6761_1_17

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_23.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Bool ec99355_6761_1_8 OAI.NumberTheory.EffectiveVojta.instNamedBool

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_24.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Bool → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Bool ec99355_6761_1_8 OAI.NumberTheory.EffectiveVojta.instNamedBool) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C Bool Primcodable.bool ec99355_6761_1_8 OAI.NumberTheory.EffectiveVojta.instNamedBool

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_25.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_26 :
    Primcodable.{0} (Prod.{0, 0} Int Nat) :=
  @Primcodable.prod.{0, 0} Int Nat ec99355_6761_1_13 ec99355_6761_1_12

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_27 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Coeff ec99355_6761_1_22

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_28 :
    Nonempty.{1} (Prod.{0, 0} Int Nat) :=
  @instNonemptyProd.{0, 0} Int Nat ec99355_6761_1_7 ec99355_6761_1_3

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_29 :
    List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @ec99355_6761_1_6 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_30 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec99355_6761_1_26

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_31.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → Zero.{0} (@Finsupp.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) Real Real.instZero) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @Finsupp.instZero.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) Real Real.instZero

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_32.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → LE.{0} (@Finsupp.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) Real Real.instZero) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @Finsupp.instLE.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) Real Real.instZero Real.instLE

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_33 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} ec99355_6761_1_28

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_34 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Coeff ec99355_6761_1_30

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_35.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_36 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec99355_6761_1_2 ec99355_6761_1_22

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_37 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Coeff List.instMonad.{0} ec99355_6761_1_33

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_38 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_36

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_39 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec99355_6761_1_18 ec99355_6761_1_30

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_40 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly ec99355_6761_1_38

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_41 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec99355_6761_1_20 ec99355_6761_1_33

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_42 :
    Primcodable.{0} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_39

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_43 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly ec99355_6761_1_42

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_44.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_37 ec99355_6761_1_27

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_45 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} ec99355_6761_1_41

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_46 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} ec99355_6761_1_45

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_47.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_37 ec99355_6761_1_27) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_34 ec99355_6761_1_37 ec99355_6761_1_27

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_48 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec99355_6761_1_5 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec99355_6761_1_40 ec99355_6761_1_40

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_49.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec99355_6761_1_26) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} ec99355_6761_1_28) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec99355_6761_1_17) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C OAI.NumberTheory.EffectiveVojta.RatCode ec99355_6761_1_26 ec99355_6761_1_28 ec99355_6761_1_17 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C Int Nat ec99355_6761_1_13 ec99355_6761_1_12 ec99355_6761_1_7 ec99355_6761_1_3 OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeInt.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_50 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec99355_6761_1_1 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec99355_6761_1_43 ec99355_6761_1_43

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_51 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec99355_6761_1_11 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec99355_6761_1_46 ec99355_6761_1_46

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_52 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec99355_6761_1_5 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec99355_6761_1_40 ec99355_6761_1_48

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_53 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedNat ec99355_6761_1_52

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_54 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Clause ec99355_6761_1_53

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_55 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec99355_6761_1_1 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec99355_6761_1_43 ec99355_6761_1_50

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_56 :
    Primcodable.{0} (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @Primcodable.prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec99355_6761_1_12 ec99355_6761_1_55

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_57 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Clause ec99355_6761_1_56

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_58 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec99355_6761_1_54 ec99355_6761_1_40

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_59 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece ec99355_6761_1_58

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_60 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec99355_6761_1_11 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec99355_6761_1_46 ec99355_6761_1_51

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_61 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) OAI.NumberTheory.EffectiveVojta.instNamedBool ec99355_6761_1_59

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_62 :
    Nonempty.{1} (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @instNonemptyProd.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec99355_6761_1_3 ec99355_6761_1_60

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_63 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Clause List.instMonad.{0} ec99355_6761_1_62

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_64 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))) :=
  @ec99355_6761_1_4 (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_27 ec99355_6761_1_61

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_65 :
    Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec99355_6761_1_57 ec99355_6761_1_43

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_66 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece ec99355_6761_1_65

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_67 :
    Primcodable.{0} (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) :=
  @Primcodable.prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) Primcodable.bool ec99355_6761_1_66

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_68 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec99355_6761_1_63 ec99355_6761_1_46

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_69 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece List.instMonad.{0} ec99355_6761_1_68

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_70 :
    Nonempty.{1} (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) :=
  @instNonemptyProd.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) ec99355_6761_1_8 ec99355_6761_1_69

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_71 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))) :=
  @ec99355_6761_1_10 (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_37 ec99355_6761_1_70

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_72.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly ec99355_6761_1_42) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} ec99355_6761_1_45) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly ec99355_6761_1_38) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec99355_6761_1_42 ec99355_6761_1_45 ec99355_6761_1_38 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_39 ec99355_6761_1_41 ec99355_6761_1_36 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec99355_6761_1_18 ec99355_6761_1_30 ec99355_6761_1_20 ec99355_6761_1_33 ec99355_6761_1_2 ec99355_6761_1_22 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C Nat ec99355_6761_1_12 ec99355_6761_1_3 OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C)) (ec99355_6761_1_49.{ec_u} C)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_73.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) ec99355_6761_1_69 ec99355_6761_1_59

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_74.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec99355_6761_1_23.{ec_u} C) (ec99355_6761_1_73.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_75.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_70 ec99355_6761_1_61

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_76.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))) ec99355_6761_1_71 ec99355_6761_1_64

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_77.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) ec99355_6761_1_69 ec99355_6761_1_59) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) ec99355_6761_1_66 ec99355_6761_1_69 ec99355_6761_1_59

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_78.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_70 ec99355_6761_1_61) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_67 ec99355_6761_1_70 ec99355_6761_1_61

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_79.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))) ec99355_6761_1_71 ec99355_6761_1_64) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))) (@ec99355_6761_1_0 (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_34 ec99355_6761_1_67) ec99355_6761_1_71 ec99355_6761_1_64

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_80.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.ContactCode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.ContactCode (@ec99355_6761_1_10 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec99355_6761_1_37 (@instNonemptyProd.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec99355_6761_1_8 (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) List.instMonad.{0} ec99355_6761_1_68))) (@ec99355_6761_1_4 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec99355_6761_1_27 (@OAI.NumberTheory.EffectiveVojta.instNamedProd Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedBool (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec99355_6761_1_58)))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.ContactCode (@ec99355_6761_1_0 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec99355_6761_1_34 (@Primcodable.prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) Primcodable.bool (@Primcodable.list.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec99355_6761_1_65))) (@ec99355_6761_1_10 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec99355_6761_1_37 (@instNonemptyProd.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec99355_6761_1_8 (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) List.instMonad.{0} ec99355_6761_1_68))) (@ec99355_6761_1_4 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec99355_6761_1_27 (@OAI.NumberTheory.EffectiveVojta.instNamedProd Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedBool (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec99355_6761_1_58)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_81.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece ec99355_6761_1_65) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece List.instMonad.{0} ec99355_6761_1_68) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece ec99355_6761_1_58) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece ec99355_6761_1_65 ec99355_6761_1_68 ec99355_6761_1_58 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec99355_6761_1_57 ec99355_6761_1_43 ec99355_6761_1_63 ec99355_6761_1_46 ec99355_6761_1_54 ec99355_6761_1_40 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C OAI.NumberTheory.EffectiveVojta.Clause ec99355_6761_1_56 ec99355_6761_1_62 ec99355_6761_1_53 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec99355_6761_1_12 ec99355_6761_1_55 ec99355_6761_1_3 ec99355_6761_1_60 OAI.NumberTheory.EffectiveVojta.instNamedNat ec99355_6761_1_52 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C) (ec99355_6761_1_14.{ec_u} C (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec99355_6761_1_43 ec99355_6761_1_50 ec99355_6761_1_46 ec99355_6761_1_51 ec99355_6761_1_40 ec99355_6761_1_48 (ec99355_6761_1_72.{ec_u} C) (ec99355_6761_1_14.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec99355_6761_1_43 ec99355_6761_1_43 ec99355_6761_1_46 ec99355_6761_1_46 ec99355_6761_1_40 ec99355_6761_1_40 (ec99355_6761_1_72.{ec_u} C) (ec99355_6761_1_72.{ec_u} C))))) (ec99355_6761_1_72.{ec_u} C))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_82.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C A B) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_83.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_70 ec99355_6761_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_78.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_84.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) ec99355_6761_1_69 ec99355_6761_1_59) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_77.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_85.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.ContactCode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.ContactCode (@ec99355_6761_1_10 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec99355_6761_1_37 (@instNonemptyProd.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec99355_6761_1_8 (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) List.instMonad.{0} ec99355_6761_1_68))) (@ec99355_6761_1_4 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec99355_6761_1_27 (@OAI.NumberTheory.EffectiveVojta.instNamedProd Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedBool (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec99355_6761_1_58)))) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_80.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_86.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_37 ec99355_6761_1_27) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_47.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_87.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_88.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} {inst : (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M A inst → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A fun (c : C) ↦ @CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (inst c) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_89.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A inst → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_90.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} {inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M A inst → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M A fun (c : C) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (inst c) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_91.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Bool → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Bool ec99355_6761_1_8 OAI.NumberTheory.EffectiveVojta.instNamedBool) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_24.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_92.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_93.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_16.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_94.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_95.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.eval.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_96.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec99355_6761_1_44.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec99355_6761_1_75.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec99355_6761_1_44.{ec_u} C) (ec99355_6761_1_75.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec99355_6761_1_82.{ec_u} C M (ec99355_6761_1_44.{ec_u} C) (ec99355_6761_1_75.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_97.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_98.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ @SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR.{ec_u} C M inst))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_99.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (ec99355_6761_1_89.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) inst (fun (c : C) ↦ Real.instCommSemiring) (@ec99355_6761_1_88.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (fun (c : C) ↦ Real.commRing) (@ec99355_6761_1_90.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (fun (c : C) ↦ Real.instField) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.r_field.{ec_u} C M inst))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_100.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec99355_6761_1_89.{ec_u} C M F inst (ec99355_6761_1_35.{ec_u} C F ec_h0) (@ec99355_6761_1_88.{ec_u} C M F (ec99355_6761_1_25.{ec_u} C F ec_h0) (@ec99355_6761_1_90.{ec_u} C M F ec_h0 (ec99355_6761_1_97.{ec_u} C F ec_h0 ec_h1 M inst_1))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_101.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_87.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_102.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_98.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_103.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_99.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_104.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_93.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_105.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_100.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_106.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Bool → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Bool ec99355_6761_1_8 OAI.NumberTheory.EffectiveVojta.instNamedBool) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_91.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_107.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_70 ec99355_6761_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_83.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_108.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) ec99355_6761_1_69 ec99355_6761_1_59) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_84.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_109.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_87.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_110.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.ContactCode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.ContactCode (@ec99355_6761_1_10 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec99355_6761_1_37 (@instNonemptyProd.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec99355_6761_1_8 (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) List.instMonad.{0} ec99355_6761_1_68))) (@ec99355_6761_1_4 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec99355_6761_1_27 (@OAI.NumberTheory.EffectiveVojta.instNamedProd Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedBool (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec99355_6761_1_58)))) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_85.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_111.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_99.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_112.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_98.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_113.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_37 ec99355_6761_1_27) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec99355_6761_1_86.{ec_u} C M gs

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_114.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_93.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_115.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec99355_6761_1_92.{ec_u} C F M xs

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_116.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_94.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_117.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_95.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_118.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec99355_6761_1_75.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec99355_6761_1_44.{ec_u} C) (ec99355_6761_1_75.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec99355_6761_1_96.{ec_u} C M (ec99355_6761_1_113.{ec_u} C M gs)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_119.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_100.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_120.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_109.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_121 :
    List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  fun (gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (x : Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ↦ ec99355_6761_1_29 gs x

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_122.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_111.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_123.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_112.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_124.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_114.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_125.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_119.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_126.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_109.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_127 :
    Bool → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  fun (proj : Bool) (ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ↦ ec99355_6761_1_21 proj ps

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_128.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_70 ec99355_6761_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_107.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_129.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Bool → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Bool ec99355_6761_1_8 OAI.NumberTheory.EffectiveVojta.instNamedBool) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (proj : Bool) ↦ ec99355_6761_1_106.{ec_u} C M proj

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_130.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_112.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_131.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec99355_6761_1_75.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec99355_6761_1_44.{ec_u} C) (ec99355_6761_1_75.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec99355_6761_1_118.{ec_u} C M gs

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_132.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_37 ec99355_6761_1_27) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec99355_6761_1_113.{ec_u} C M gs

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_133.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) ec99355_6761_1_69 ec99355_6761_1_59) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ↦ ec99355_6761_1_108.{ec_u} C M ps

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_134.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_111.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_135.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec99355_6761_1_115.{ec_u} C F M xs

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_136.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_114.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_137.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Bool → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_70 ec99355_6761_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (proj : Bool) (ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ↦ ec99355_6761_1_128.{ec_u} C M (ec99355_6761_1_15 proj ps)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_138.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_116.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_139.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_117.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_140.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → Bool → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))) ec99355_6761_1_71 ec99355_6761_1_64) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (proj : Bool) (ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ↦ ec99355_6761_1_79.{ec_u} C M (ec99355_6761_1_19 gs (ec99355_6761_1_127 proj ps))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_141.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_119.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_142.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → Bool → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec99355_6761_1_44.{ec_u} C) (ec99355_6761_1_75.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (gs : List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (proj : Bool) (ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ↦ ec99355_6761_1_131.{ec_u} C M gs (ec99355_6761_1_128.{ec_u} C M (ec99355_6761_1_127 proj ps))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_143.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Bool → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec99355_6761_1_23.{ec_u} C) (ec99355_6761_1_73.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (proj : Bool) (ps : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ↦ @ec99355_6761_1_82.{ec_u} C M (ec99355_6761_1_23.{ec_u} C) (ec99355_6761_1_73.{ec_u} C) (ec99355_6761_1_129.{ec_u} C M proj) (ec99355_6761_1_133.{ec_u} C M ps)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_144.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_126.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_145.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_136.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_146.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_126.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_147.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_134.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_148.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_130.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_149.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_136.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_150.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_141.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_151.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_146.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_152.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_147.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_153.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_148.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_154.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_149.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_155.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_150.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_156.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_126.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_157.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_134.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_158.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_130.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_159.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_136.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_160.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_138.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_161.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_139.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_162.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_141.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_163.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_156.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_164.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_157.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_165.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_158.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_166.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_159.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_167.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_162.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_168.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_163.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_169.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_165.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_170.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_164.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_171.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_166.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_172.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_167.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_173.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_156.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_174.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_157.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_175.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_158.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_176.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_159.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_177.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_161.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_178.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_160.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_179.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_162.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_180.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_173.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_181.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_174.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_182.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_175.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_183.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_176.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_184.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_179.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_185.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_180.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_186.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_181.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_187.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_182.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_188.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_183.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_189.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_184.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_190.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_173.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_191.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_174.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_192.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_175.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_193.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_176.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_194.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_177.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_195.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_178.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_196.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_179.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_197.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_190.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_198.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_191.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_199.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) ↦ ec99355_6761_1_192.{ec_u} C M inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_200.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_193.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_201.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec99355_6761_1_196.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_203.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} {inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M A inst → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M A fun (c : C) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (inst c) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_204.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Bool → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Bool ec99355_6761_1_8 OAI.NumberTheory.EffectiveVojta.instNamedBool) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_24.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_205.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_206.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A inst → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_207.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec99355_6761_1_70 ec99355_6761_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_78.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_208.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) ec99355_6761_1_37 ec99355_6761_1_27) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_47.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_209.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) ec99355_6761_1_69 ec99355_6761_1_59) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec99355_6761_1_77.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_210.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} {inst : (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M A inst → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A fun (c : C) ↦ @CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (inst c) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_211.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C A B) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_212.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F inst → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_213.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec99355_6761_1_44.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec99355_6761_1_44.{ec_u} C) B) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec99355_6761_1_211.{ec_u} C M (ec99355_6761_1_44.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_214.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_6761_1_16.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_6761_1_215.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_6761_1_216.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec99355_6761_1_23.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec99355_6761_1_73.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec99355_6761_1_23.{ec_u} C) (ec99355_6761_1_73.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec99355_6761_1_211.{ec_u} C M (ec99355_6761_1_23.{ec_u} C) (ec99355_6761_1_73.{ec_u} C)

end OAI.NumberTheory.EffectiveVojta.ContactReading
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
theorem ec27162_8072_1_5598 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) (f : Real → Prop), @Eq.{1} Real (ec27162_8072_1_4239 A D κ H c S θ L) (ec27162_8072_1_4134 H T) → @Eq.{1} Prop (f (ec27162_8072_1_4239 A D κ H c S θ L)) (f (ec27162_8072_1_4134 H T)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) ↦ ec27162_8072_1_5284 A D κ H c S θ L T

omit g in
theorem ec27162_8072_1_5609 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ ec27162_8072_1_5353 B T

omit g in
theorem ec27162_8072_1_5676 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_212 (ec27162_8072_1_1616 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_5451 B T

omit g in
theorem ec27162_8072_1_5770 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ ec27162_8072_1_5409 B T

omit g in
theorem ec27162_8072_1_5811 :
    ∀ (H c B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1520 d) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5497 H c B T

omit g in
theorem ec27162_8072_1_5863 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ A D κ H c S i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A H)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5548 A D κ H c S

omit g in
theorem ec27162_8072_1_5884 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) (f : Real → Prop), @Eq.{1} Real (ec27162_8072_1_4239 A D κ H c S θ L) (ec27162_8072_1_4134 H T) → @Eq.{1} Prop (f (ec27162_8072_1_4239 A D κ H c S θ L)) (f (ec27162_8072_1_4134 H T)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) ↦ ec27162_8072_1_5598 A D κ H c S θ L T

omit g in
theorem ec27162_8072_1_5920 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_212 (ec27162_8072_1_1616 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_5676 B T

omit g in
theorem ec27162_8072_1_5930 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ ec27162_8072_1_5609 B T

omit g in
theorem ec27162_8072_1_5931 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ ec27162_8072_1_5770 B T

omit g in
theorem ec27162_8072_1_5938 :
    ∀ (H c B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1520 d) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5811 H c B T

omit g in
theorem ec27162_8072_1_5940 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1333 (ec27162_8072_1_4261 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5831 H c B T

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

@[reducible] noncomputable def ec85815_2805_1_218 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_62

@[reducible] noncomputable def ec85815_2805_1_225 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_77

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


