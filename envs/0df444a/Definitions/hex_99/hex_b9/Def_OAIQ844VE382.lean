-- Prove2me | Definitions.hex_99.hex_b9.Def_OAIQ844VE382
-- name    : OAIQ844VE382
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:38:36.495553+00:00
-- url     : https://prove2.me/theorems/99b99754-a907-5adf-ad42-ce088739b59f
-- title:
--   Definitions bundle OAIQ844VE382 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 223 declarations of OpenAI's Lean: 215 definitions and 8 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_100`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_101`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_102`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_103`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_104`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_105`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_106`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_107`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_108`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_109`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_110`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_111`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_112`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_113`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_114`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_115`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_116`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_117`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_118`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_119`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_120`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_121`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_122`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_123`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_124`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_125`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_126`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_127`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_128`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_129`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_130`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_131`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_132`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_133`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_134`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_135`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_136`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_137`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_138`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_139` and 175 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ContactReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ContactReading/Transfer.lean), [`EffectiveVojta_CutSolver_Feasibility`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/CutSolver/Feasibility.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), `NumberTheory_EffectiveVojta_CutSolver_Feasibility`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE373`, `OAIQ844VE376` and `OAIQ844VE379` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE392`, `OAIQ844VE393` and `OAIQ844VE395`.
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
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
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
import Mathlib.AlgebraicGeometry.Properties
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
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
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
import Definitions.hex_9f.hex_e0.Def_OAIQ844VE373
import Definitions.hex_09.hex_26.Def_OAIQ844VE376
import Definitions.hex_d3.hex_cb.Def_OAIQ844VE379

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ContactReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_100.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_97.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_101.{ec_u} :
    (C : Type ec_u) → (F A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_97.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_102.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_97.{ec_u} C F)) (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_103.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_3.{ec_u} C (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_97.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_104.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_105.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_106.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_107.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_108.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_109.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_110.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_3.{ec_u} C (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_111.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_112.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_113.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_114.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_115.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_116.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_115.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_117.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_112.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_118.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_115.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_119.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_112.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_120.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_60.{ec_u} C) (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_60.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_113.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_60.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_121.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_3.{ec_u} C (ec99355_2977_1_60.{ec_u} C) (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_122.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_123.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_124.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_125.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_11.{ec_u} C F (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_126.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_127.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_128.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_129.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_130.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_131.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_132.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_131.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_133.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_127.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_134.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_133.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_135.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_127.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_136.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_135.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_137.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_126.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec99355_2977_1_26 (ec99355_2977_1_55.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_138.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_86.{ec_u} C) (ec99355_2977_1_87.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_139.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_3.{ec_u} C (ec99355_2977_1_82.{ec_u} C) (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_140.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_139.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_139.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_139.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_141.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_87.{ec_u} C) (ec99355_2977_1_88.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_142.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_75.{ec_u} C) (ec99355_2977_1_139.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_75.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_139.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_75.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_143.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_3.{ec_u} C (ec99355_2977_1_75.{ec_u} C) (ec99355_2977_1_139.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_144.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_145.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_146.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_147.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_148.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_149.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_23.{ec_u} C F (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_150.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_151.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_152.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_153.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_154.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_9.{ec_u} C F) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_150.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_155.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_151.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_156.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_23.{ec_u} C F (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_157.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_158.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_159.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_160.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_161.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_162.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_163.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_164.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_11.{ec_u} C F (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_165.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_163.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_166.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_158.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_167.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) F (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_165.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_168.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_169.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_170.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_171.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_172.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_173.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_174.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_175.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_168.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_176.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_163.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_177.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_174.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_178.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_174.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_179.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_9.{ec_u} C F) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_174.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_180.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_170.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_181.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_9.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_179.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_182.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec99355_2977_1_94.{ec_u} C F)) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec99355_2977_1_95.{ec_u} C F (ec99355_2977_1_9.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_91.{ec_u} C F) (ec99355_2977_1_9.{ec_u} C F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_183.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_72.{ec_u} C) (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_72.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_162.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_72.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_184.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_3.{ec_u} C (ec99355_2977_1_72.{ec_u} C) (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_185.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_186.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_187.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_188.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_11.{ec_u} C F (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_189.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_190.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_191.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_192.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_193.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_194.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_195.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_196.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_197.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_198.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_196.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_199.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_194.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_200.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_107.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_102.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_201.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_196.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_202.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_203.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_23.{ec_u} C F (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_204.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_201.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_205.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_206.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_207.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_208.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_209.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_210.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_211.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_212.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_209.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_213.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_11.{ec_u} C F (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_214.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_209.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_215.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_206.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_216.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_9.{ec_u} C F) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_209.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_217.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_218.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_219.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_214.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_220.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_221.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_222.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_218.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_223.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_218.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_224.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_110.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_111.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_108.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_225.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_191.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec99355_2977_1_26 (ec99355_2977_1_55.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_226.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_211.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec99355_2977_1_26 (ec99355_2977_1_55.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_227.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_132.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_121.{ec_u} C F ec_h0 ec_h1) F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_228.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_28.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_135.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_28.{ec_u} C) (ec99355_2977_1_126.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_48.{ec_u} C) ec99355_2977_1_22 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_229.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec99355_2977_1_94.{ec_u} C F)) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec99355_2977_1_95.{ec_u} C F F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec99355_2977_1_93.{ec_u} C F F (ec99355_2977_1_9.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_89.{ec_u} C) F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_230.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) F (ec99355_2977_1_227.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_231.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_152.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_148.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_232.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_170.{ec_u} C F ec_h0 ec_h1 F (@ec99355_2977_1_162.{ec_u} C F ec_h0 ec_h1 F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_233.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_39.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_177.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_39.{ec_u} C F) (ec99355_2977_1_168.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_47.{ec_u} C F) ec99355_2977_1_25 fun (c : C) (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) xs x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_234.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec99355_2977_1_94.{ec_u} C F)) (ec99355_2977_1_36.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec99355_2977_1_95.{ec_u} C F (ec99355_2977_1_36.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec99355_2977_1_93.{ec_u} C F (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_90.{ec_u} C (ec99355_2977_1_36.{ec_u} C) F (@ec99355_2977_1_70.{ec_u} C (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_86.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_67.{ec_u} C) (ec99355_2977_1_36.{ec_u} C)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_235.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_199.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1) F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_236.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_215.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_202.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_237.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_75.{ec_u} C) (ec99355_2977_1_139.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_82.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_140.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_82.{ec_u} C) (ec99355_2977_1_75.{ec_u} C) (@ec99355_2977_1_113.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_82.{ec_u} C))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_238.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_217.{ec_u} C F ec_h0 ec_h1 F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_239.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_216.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec99355_2977_1_211.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_19.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_240.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) F (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_72.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_187.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_72.{ec_u} C) F (ec99355_2977_1_183.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_241.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_28.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_201.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_28.{ec_u} C) (ec99355_2977_1_191.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_48.{ec_u} C) ec99355_2977_1_22 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_242.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_28.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_214.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_28.{ec_u} C) (ec99355_2977_1_211.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_48.{ec_u} C) ec99355_2977_1_22 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_243.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec99355_2977_1_94.{ec_u} C F)) (ec99355_2977_1_63.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec99355_2977_1_95.{ec_u} C F (ec99355_2977_1_63.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec99355_2977_1_93.{ec_u} C F (ec99355_2977_1_63.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_90.{ec_u} C (ec99355_2977_1_63.{ec_u} C) F (@ec99355_2977_1_70.{ec_u} C (ec99355_2977_1_63.{ec_u} C) (ec99355_2977_1_86.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec99355_2977_1_67.{ec_u} C) (ec99355_2977_1_63.{ec_u} C) (ec99355_2977_1_36.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_5.{ec_u} C) (ec99355_2977_1_63.{ec_u} C))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_244.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_230.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_126.{ec_u} C F ec_h0 ec_h1 F ec99355_2977_1_30 (ec99355_2977_1_68.{ec_u} C F ec_h0))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_245.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_103.{ec_u} C F ec_h0 ec_h1)) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_105.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (@ec99355_2977_1_99.{ec_u} C F F (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_229.{ec_u} C F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_246.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_180.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_167.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_153.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_247.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) F (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_9.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_187.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) F (@ec99355_2977_1_165.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_72.{ec_u} C) (ec99355_2977_1_153.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_248.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_192.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_235.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_249.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec99355_2977_1_94.{ec_u} C F)) (ec99355_2977_1_86.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec99355_2977_1_95.{ec_u} C F (ec99355_2977_1_86.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec99355_2977_1_93.{ec_u} C F (ec99355_2977_1_86.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_90.{ec_u} C (ec99355_2977_1_86.{ec_u} C) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec99355_2977_1_69.{ec_u} C) (ec99355_2977_1_86.{ec_u} C))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_250.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_133.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec99355_2977_1_127.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_17.{ec_u} C F) (ec99355_2977_1_126.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_52.{ec_u} C F ec_h0 ec_h1) ec99355_2977_1_21 (ec99355_2977_1_76.{ec_u} C F ec_h0 ec_h1)) (@ec99355_2977_1_131.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (@ec99355_2977_1_122.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) F (@ec99355_2977_1_118.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_60.{ec_u} C) (ec99355_2977_1_108.{ec_u} C F ec_h0 ec_h1)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_251.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_152.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_147.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_140.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_75.{ec_u} C) (@ec99355_2977_1_118.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_82.{ec_u} C) (ec99355_2977_1_108.{ec_u} C F ec_h0 ec_h1))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_252.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1)) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_147.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_140.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_75.{ec_u} C) (@ec99355_2977_1_116.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_82.{ec_u} C) (ec99355_2977_1_245.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_253.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_190.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_248.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_191.{ec_u} C F ec_h0 ec_h1 F ec99355_2977_1_30 (ec99355_2977_1_68.{ec_u} C F ec_h0))) (ec99355_2977_1_195.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_254.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) F (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_187.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) F (@ec99355_2977_1_176.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_72.{ec_u} C) (ec99355_2977_1_251.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_255.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_36.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_152.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_147.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_140.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_75.{ec_u} C) (@ec99355_2977_1_115.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_82.{ec_u} C) (@ec99355_2977_1_105.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (@ec99355_2977_1_99.{ec_u} C F (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_234.{ec_u} C F))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_256.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_193.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_254.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_257.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) F (ec99355_2977_1_184.{ec_u} C F ec_h0 ec_h1)) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_187.{ec_u} C F ec_h0 ec_h1 F F (@ec99355_2977_1_163.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_72.{ec_u} C) (@ec99355_2977_1_152.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_252.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_258.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_198.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec99355_2977_1_196.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_17.{ec_u} C F) (ec99355_2977_1_191.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_52.{ec_u} C F ec_h0 ec_h1) ec99355_2977_1_21 (ec99355_2977_1_76.{ec_u} C F ec_h0 ec_h1)) (@ec99355_2977_1_194.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_254.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_259.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_157.{ec_u} C F ec_h0 ec_h1 (@ec99355_2977_1_160.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_36.{ec_u} C) (@ec99355_2977_1_158.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_255.{ec_u} C F ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_36.{ec_u} C) ec99355_2977_1_33 fun (x : C) ↦ Bool.true))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_260.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_212.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec99355_2977_1_209.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_17.{ec_u} C F) (ec99355_2977_1_211.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_52.{ec_u} C F ec_h0 ec_h1) ec99355_2977_1_21 (ec99355_2977_1_76.{ec_u} C F ec_h0 ec_h1)) (@ec99355_2977_1_206.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_256.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_261.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_178.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec99355_2977_1_178.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_28.{ec_u} C) (ec99355_2977_1_168.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_48.{ec_u} C) ec99355_2977_1_22 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (@ec99355_2977_1_177.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec99355_2977_1_174.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_17.{ec_u} C F) (ec99355_2977_1_168.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_52.{ec_u} C F ec_h0 ec_h1) ec99355_2977_1_21 (ec99355_2977_1_76.{ec_u} C F ec_h0 ec_h1)) (@ec99355_2977_1_170.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (@ec99355_2977_1_176.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_251.{ec_u} C F ec_h0 ec_h1)))) (ec99355_2977_1_232.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_262.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_51.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_150.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_51.{ec_u} C F) (@ec99355_2977_1_150.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_78.{ec_u} C) (ec99355_2977_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_78.{ec_u} C) (ec99355_2977_1_56.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 190174129935955532134383779) (instOfNatNat (nat_lit 190174129935955532134383779)))) fun (x : C) (r : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_78.{ec_u} C) x) (β : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (xs ys : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_9.{ec_u} C F) x) ↦ @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_9.{ec_u} C F) x) (Set.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x))) (@Set.instMembership.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x))) (@OAI.NumberTheory.EffectiveVojta.Recipe.eval (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x) r β xs) ys) (@ec99355_2977_1_151.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_82.{ec_u} C) (@ec99355_2977_1_147.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_82.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_237.{ec_u} C F ec_h0 ec_h1)))) (@ec99355_2977_1_151.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_252.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_263.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_169.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_246.{ec_u} C F ec_h0 ec_h1) (@ec99355_2977_1_179.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_174.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_13.{ec_u} C F) (ec99355_2977_1_41.{ec_u} C F) (ec99355_2977_1_168.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_13.{ec_u} C F) (ec99355_2977_1_41.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 549505719688911258173871358) (instOfNatNat (nat_lit 549505719688911258173871358)))) fun (x : C) ↦ @List.map.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x)) (@ec99355_2977_1_177.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_13.{ec_u} C F) (ec99355_2977_1_168.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_4.{ec_u} C F (ec99355_2977_1_13.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))) fun (c : C) (x y : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c))))))) x y) (ec99355_2977_1_232.{ec_u} C F ec_h0 ec_h1))) (ec99355_2977_1_180.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_167.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_231.{ec_u} C F ec_h0 ec_h1))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_264.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_28.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_241.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_258.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_235.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_265.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_258.{ec_u} C F ec_h0 ec_h1 (@ec99355_2977_1_198.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_191.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_13.{ec_u} C F) ec99355_2977_1_29 (ec99355_2977_1_71.{ec_u} C F ec_h0)) (ec99355_2977_1_235.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_266.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_222.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec99355_2977_1_218.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_17.{ec_u} C F) (ec99355_2977_1_221.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_52.{ec_u} C F ec_h0 ec_h1) ec99355_2977_1_21 (ec99355_2977_1_76.{ec_u} C F ec_h0 ec_h1)) (@ec99355_2977_1_217.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (@ec99355_2977_1_205.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) F (ec99355_2977_1_256.{ec_u} C F ec_h0 ec_h1)))) (ec99355_2977_1_238.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_267.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_261.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_168.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec99355_2977_1_26 (ec99355_2977_1_55.{ec_u} C))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_268.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_39.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_154.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_39.{ec_u} C F) (ec99355_2977_1_262.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_269.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_171.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_263.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_270.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_32.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_198.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_32.{ec_u} C F) (@ec99355_2977_1_196.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_59.{ec_u} C) (ec99355_2977_1_45.{ec_u} C F) (ec99355_2977_1_191.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_65.{ec_u} C F) ec99355_2977_1_24 (ec99355_2977_1_42.{ec_u} C F ec_h0)) (@ec99355_2977_1_194.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_72.{ec_u} C) (ec99355_2977_1_240.{ec_u} C F ec_h0 ec_h1))) (ec99355_2977_1_199.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_257.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_271.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_204.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_264.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_272.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_172.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_267.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_273.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_85.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_146.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_83.{ec_u} C) (ec99355_2977_1_85.{ec_u} C) (ec99355_2977_1_144.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_83.{ec_u} C) (ec99355_2977_1_85.{ec_u} C)) ec99355_2977_1_25 fun (c : C) (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_83.{ec_u} C) c) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_83.{ec_u} C) c)) ↦ @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_83.{ec_u} C) c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_83.{ec_u} C) c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_83.{ec_u} C) c)) xs x) (@ec99355_2977_1_146.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_75.{ec_u} C) (ec99355_2977_1_83.{ec_u} C) (@ec99355_2977_1_146.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_82.{ec_u} C) (ec99355_2977_1_92.{ec_u} C) (ec99355_2977_1_144.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_82.{ec_u} C) (ec99355_2977_1_92.{ec_u} C)) ec99355_2977_1_27 fun (x : C) ↦ @Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_82.{ec_u} C) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_75.{ec_u} C) x)) (@ec99355_2977_1_145.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_82.{ec_u} C) (ec99355_2977_1_237.{ec_u} C F ec_h0 ec_h1))) (@ec99355_2977_1_145.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_75.{ec_u} C) (ec99355_2977_1_142.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_274.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_196.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) F (ec99355_2977_1_270.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_275.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_271.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_225.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_276.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_28.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_241.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_265.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_277.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_28.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_223.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_28.{ec_u} C) (ec99355_2977_1_221.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_48.{ec_u} C) ec99355_2977_1_22 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (ec99355_2977_1_266.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_278.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_84.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_143.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_146.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_84.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec99355_2977_1_273.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_279.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_197.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_275.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_280.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_32.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_212.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_32.{ec_u} C F) (@ec99355_2977_1_209.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_59.{ec_u} C) (ec99355_2977_1_45.{ec_u} C F) (ec99355_2977_1_211.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_65.{ec_u} C F) ec99355_2977_1_24 (ec99355_2977_1_42.{ec_u} C F ec_h0)) (@ec99355_2977_1_206.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_72.{ec_u} C) (@ec99355_2977_1_193.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_72.{ec_u} C) (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_240.{ec_u} C F ec_h0 ec_h1)))) (@ec99355_2977_1_206.{ec_u} C F ec_h0 ec_h1 F (@ec99355_2977_1_193.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_257.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_281.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_204.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_276.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_282.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_223.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec99355_2977_1_277.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_283.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_129.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_128.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_136.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_228.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_250.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_227.{ec_u} C F ec_h0 ec_h1))) (ec99355_2977_1_137.{ec_u} C F ec_h0 ec_h1))) (ec99355_2977_1_128.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_136.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_228.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_250.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_134.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_126.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_13.{ec_u} C F) ec99355_2977_1_29 (ec99355_2977_1_71.{ec_u} C F ec_h0)) (ec99355_2977_1_227.{ec_u} C F ec_h0 ec_h1)))) (ec99355_2977_1_137.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_284.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_157.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_259.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec99355_2977_1_156.{ec_u} C F ec_h0 ec_h1))) (@ec99355_2977_1_160.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_166.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_153.{ec_u} C F ec_h0 ec_h1)) (ec99355_2977_1_166.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_231.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_285.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) (ec99355_2977_1_88.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec99355_2977_1_100.{ec_u} C F (ec99355_2977_1_87.{ec_u} C) (ec99355_2977_1_88.{ec_u} C) (@ec99355_2977_1_100.{ec_u} C F (ec99355_2977_1_63.{ec_u} C) (ec99355_2977_1_141.{ec_u} C) (ec99355_2977_1_101.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_63.{ec_u} C) (ec99355_2977_1_141.{ec_u} C)) ec99355_2977_1_27 fun (x : C) ↦ @Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_63.{ec_u} C) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_87.{ec_u} C) x)) (@ec99355_2977_1_98.{ec_u} C F (ec99355_2977_1_63.{ec_u} C) (ec99355_2977_1_243.{ec_u} C F))) (@ec99355_2977_1_100.{ec_u} C F (ec99355_2977_1_86.{ec_u} C) (ec99355_2977_1_87.{ec_u} C) (@ec99355_2977_1_100.{ec_u} C F (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_138.{ec_u} C) (ec99355_2977_1_101.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_138.{ec_u} C)) ec99355_2977_1_27 fun (x : C) ↦ @Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_36.{ec_u} C) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec99355_2977_1_86.{ec_u} C) x)) (@ec99355_2977_1_98.{ec_u} C F (ec99355_2977_1_36.{ec_u} C) (ec99355_2977_1_234.{ec_u} C F))) (@ec99355_2977_1_98.{ec_u} C F (ec99355_2977_1_86.{ec_u} C) (ec99355_2977_1_249.{ec_u} C F)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_286.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_189.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_279.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_287.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_216.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_280.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_288.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_281.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_225.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_289.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_282.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_221.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec99355_2977_1_26 (ec99355_2977_1_55.{ec_u} C))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_290.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_197.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_288.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_291.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_213.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_220.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_289.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_292.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) (ec99355_2977_1_54.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_100.{ec_u} C F (ec99355_2977_1_81.{ec_u} C) (ec99355_2977_1_54.{ec_u} C F) (ec99355_2977_1_101.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec99355_2977_1_81.{ec_u} C) (ec99355_2977_1_54.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 10752202882006647069736956) (instOfNatNat (nat_lit 10752202882006647069736956)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.ContactReading (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x) (ec_h1 x)) (ec99355_2977_1_285.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_293.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_39.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_268.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_155.{ec_u} C F ec_h0 ec_h1 (@ec99355_2977_1_147.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_9.{ec_u} C F) (@ec99355_2977_1_140.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_75.{ec_u} C) (@ec99355_2977_1_115.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_82.{ec_u} C) (@ec99355_2977_1_105.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_18.{ec_u} C F ec_h0 ec_h1) (@ec99355_2977_1_99.{ec_u} C F (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_20.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_182.{ec_u} C F)))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_294.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_188.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_274.{ec_u} C F ec_h0 ec_h1 (@ec99355_2977_1_194.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_247.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_295.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) (ec99355_2977_1_49.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_100.{ec_u} C F F (ec99355_2977_1_49.{ec_u} C F) (ec99355_2977_1_292.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_296.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_287.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_236.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_297.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_154.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec99355_2977_1_293.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_298.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_207.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_296.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_299.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_129.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_130.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_244.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec99355_2977_1_125.{ec_u} C F ec_h0 ec_h1))) (ec99355_2977_1_283.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_300.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) (ec99355_2977_1_49.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_295.{ec_u} C F ec_h0 ec_h1 (@ec99355_2977_1_98.{ec_u} C F F (ec99355_2977_1_229.{ec_u} C F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_301.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_298.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_211.{ec_u} C F ec_h0 ec_h1 F ec99355_2977_1_30 (ec99355_2977_1_68.{ec_u} C F ec_h0))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_302.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_203.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_212.{ec_u} C F ec_h0 ec_h1 F (ec99355_2977_1_211.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_13.{ec_u} C F) ec99355_2977_1_29 (ec99355_2977_1_71.{ec_u} C F ec_h0)) (ec99355_2977_1_296.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_303.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec99355_2977_1_164.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_269.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_172.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_181.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_233.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_175.{ec_u} C F ec_h0 ec_h1 ec99355_2977_1_26 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddMonoidWithOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c))))))))) (ec99355_2977_1_246.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_304.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) (ec99355_2977_1_9.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_97.{ec_u} C F) (ec99355_2977_1_28.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec99355_2977_1_100.{ec_u} C F (ec99355_2977_1_9.{ec_u} C F) (ec99355_2977_1_28.{ec_u} C) (ec99355_2977_1_300.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_305.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec99355_2977_1_149.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec99355_2977_1_297.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_155.{ec_u} C F ec_h0 ec_h1 (ec99355_2977_1_148.{ec_u} C F ec_h0 ec_h1))

end Internal

end OAI.NumberTheory.EffectiveVojta.ContactReading
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_CutSolver_Feasibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rejection of feasible exceptional equations

Suppose a patch contains a point outside the proposed zero locus over every
algebraically closed extension of ℚ. Transfer to the interpreted algebraic closure
then establishes validity of the equation internally. Rejection therefore yields
a counterexample with the required slack, uniformly in the input codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
open ManySortedModel

universe u
variable {C : Type u}

variable {L G : Type} {F : Fam C} [∀ c, Field (F c)] (D : Ctx L G F)

variable [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G]

variable [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G]

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_344.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → (ec_h5 : Primcodable.{0} L) → (ec_h6 : Primcodable.{0} G) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_13.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec27823_3197_1_77.{ec_u} C M k) (ec27823_3197_1_117.{ec_u} C M q) (ec27823_3197_1_104.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_13.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) (y : G), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_130.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)) (ec27823_3197_1_140.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 M (ec27823_3197_1_42 L G x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_125.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4) (ec27823_3197_1_138.{ec_u} C L ec_h1 ec_h3 ec_h5 M x) (ec27823_3197_1_31.{ec_u} C G ec_h2 ec_h4 ec_h6 M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Coeff) (y : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_125.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_138.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_32 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_59.{ec_u} C) (ec27823_3197_1_114.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_77.{ec_u} C M x) (ec27823_3197_1_127.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) (y : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_108.{ec_u} C)) (ec27823_3197_1_124.{ec_u} C M (ec27823_3197_1_23 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_96.{ec_u} C) (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_115.{ec_u} C M x) (ec27823_3197_1_47.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_96.{ec_u} C)) (ec27823_3197_1_115.{ec_u} C M (ec27823_3197_1_14 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_91.{ec_u} C) (ec27823_3197_1_47.{ec_u} C M x) (ec27823_3197_1_104.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (n : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_38.{ec_u} C)) (ec27823_3197_1_47.{ec_u} C M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) fun (c : C) ↦ instNatCastNat) n)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec27823_3197_1_214.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.EqPatch) (y : L), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_123.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_8 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_117.{ec_u} C M x) (ec27823_3197_1_28.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reliable.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6))))))))) :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) (ec_h7 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) ↦ ec27823_3197_1_235.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h8 (ec27823_3197_1_343.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_345.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → (ec_h5 : Primcodable.{0} L) → (ec_h6 : Primcodable.{0} G) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) (y : G), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_130.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)) (ec27823_3197_1_140.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 M (ec27823_3197_1_42 L G x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_125.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4) (ec27823_3197_1_138.{ec_u} C L ec_h1 ec_h3 ec_h5 M x) (ec27823_3197_1_31.{ec_u} C G ec_h2 ec_h4 ec_h6 M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Coeff) (y : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_125.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_138.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_32 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_59.{ec_u} C) (ec27823_3197_1_114.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_77.{ec_u} C M x) (ec27823_3197_1_127.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) (y : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_108.{ec_u} C)) (ec27823_3197_1_124.{ec_u} C M (ec27823_3197_1_23 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_96.{ec_u} C) (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_115.{ec_u} C M x) (ec27823_3197_1_47.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_96.{ec_u} C)) (ec27823_3197_1_115.{ec_u} C M (ec27823_3197_1_14 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_91.{ec_u} C) (ec27823_3197_1_47.{ec_u} C M x) (ec27823_3197_1_104.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (n : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_38.{ec_u} C)) (ec27823_3197_1_47.{ec_u} C M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) fun (c : C) ↦ instNatCastNat) n)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec27823_3197_1_214.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.EqPatch) (y : L), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_123.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_8 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_117.{ec_u} C M x) (ec27823_3197_1_28.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reliable.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6)))))))) :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) (ec_h7 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) ↦ ec27823_3197_1_229.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 (ec27823_3197_1_344.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 ec_h8)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_346.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → (ec_h5 : Primcodable.{0} L) → (ec_h6 : Primcodable.{0} G) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Coeff) (y : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_125.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_138.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_32 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_59.{ec_u} C) (ec27823_3197_1_114.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_77.{ec_u} C M x) (ec27823_3197_1_127.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) (y : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_108.{ec_u} C)) (ec27823_3197_1_124.{ec_u} C M (ec27823_3197_1_23 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_96.{ec_u} C) (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_115.{ec_u} C M x) (ec27823_3197_1_47.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_96.{ec_u} C)) (ec27823_3197_1_115.{ec_u} C M (ec27823_3197_1_14 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_91.{ec_u} C) (ec27823_3197_1_47.{ec_u} C M x) (ec27823_3197_1_104.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (n : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_38.{ec_u} C)) (ec27823_3197_1_47.{ec_u} C M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) fun (c : C) ↦ instNatCastNat) n)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec27823_3197_1_214.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.EqPatch) (y : L), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_123.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_8 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_117.{ec_u} C M x) (ec27823_3197_1_28.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reliable.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6))))))) :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) (ec_h7 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) (ec_h9 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4) ↦ ec27823_3197_1_230.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h8 ec_h9 (ec27823_3197_1_345.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 ec_h8)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_347.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → (ec_h5 : Primcodable.{0} L) → (ec_h6 : Primcodable.{0} G) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) (y : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_108.{ec_u} C)) (ec27823_3197_1_124.{ec_u} C M (ec27823_3197_1_23 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_96.{ec_u} C) (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_115.{ec_u} C M x) (ec27823_3197_1_47.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_96.{ec_u} C)) (ec27823_3197_1_115.{ec_u} C M (ec27823_3197_1_14 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_91.{ec_u} C) (ec27823_3197_1_47.{ec_u} C M x) (ec27823_3197_1_104.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (n : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_38.{ec_u} C)) (ec27823_3197_1_47.{ec_u} C M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) fun (c : C) ↦ instNatCastNat) n)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec27823_3197_1_214.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.EqPatch) (y : L), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_123.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_8 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_117.{ec_u} C M x) (ec27823_3197_1_28.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reliable.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6)))))) :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) (ec_h7 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) (ec_h9 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4) ↦ ec27823_3197_1_227.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h8 (ec27823_3197_1_346.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 ec_h8 ec_h9)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_348.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → (ec_h5 : Primcodable.{0} L) → (ec_h6 : Primcodable.{0} G) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_96.{ec_u} C)) (ec27823_3197_1_115.{ec_u} C M (ec27823_3197_1_14 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_91.{ec_u} C) (ec27823_3197_1_47.{ec_u} C M x) (ec27823_3197_1_104.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (n : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_38.{ec_u} C)) (ec27823_3197_1_47.{ec_u} C M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) fun (c : C) ↦ instNatCastNat) n)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec27823_3197_1_214.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.EqPatch) (y : L), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_123.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_8 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_117.{ec_u} C M x) (ec27823_3197_1_28.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reliable.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6))))) :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) (ec_h7 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) (ec_h9 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4) ↦ ec27823_3197_1_224.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 (ec27823_3197_1_347.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 ec_h8 ec_h9)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_349.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → (ec_h5 : Primcodable.{0} L) → (ec_h6 : Primcodable.{0} G) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (n : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_38.{ec_u} C)) (ec27823_3197_1_47.{ec_u} C M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) fun (c : C) ↦ instNatCastNat) n)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec27823_3197_1_214.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.EqPatch) (y : L), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_123.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_8 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_117.{ec_u} C M x) (ec27823_3197_1_28.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reliable.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6)))) :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) (ec_h7 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) (ec_h9 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4) ↦ ec27823_3197_1_222.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 (ec27823_3197_1_348.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 ec_h8 ec_h9)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_350.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → (ec_h5 : Primcodable.{0} L) → (ec_h6 : Primcodable.{0} G) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec27823_3197_1_214.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.EqPatch) (y : L), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_123.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_8 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_117.{ec_u} C M x) (ec27823_3197_1_28.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reliable.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6))) :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) (ec_h7 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) (ec_h9 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4) ↦ ec27823_3197_1_220.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 (ec27823_3197_1_349.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 ec_h8 ec_h9)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_351.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → (ec_h5 : Primcodable.{0} L) → (ec_h6 : Primcodable.{0} G) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.EqPatch) (y : L), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)) (ec27823_3197_1_123.{ec_u} C L ec_h1 ec_h3 ec_h5 M (ec27823_3197_1_8 L x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_117.{ec_u} C M x) (ec27823_3197_1_28.{ec_u} C L ec_h1 ec_h3 ec_h5 M y))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reliable.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6)) :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) (ec_h7 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) (ec_h9 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C G ec_h6 ec_h2 ec_h4) ↦ ec27823_3197_1_336.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 (ec27823_3197_1_350.{ec_u} C L G F ec_h0 D ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 ec_h8 ec_h9)

end OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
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
theorem ec27162_8072_1_5494 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1333 (ec27162_8072_1_4261 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5193 H c B T

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

namespace Setup

variable {P} (C : Setup P)

/-- Simulation modulus. -/
def modulus (i : Label P) : ℕ := P.prime i ^ P.prec C.T

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.NumberTheory_EffectiveVojta_CutSolver_Feasibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Auxiliary proofs of OAI.NumberTheory.EffectiveVojta.CutSolver.Feasibility's original definitions, named here because the de-meta'd
definitions no longer make them (oai-demeta auxfix.py). -/

section

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem OAI.EcAux.ecaux_5bea9782a5 : ∀ {L : Type} [Nonempty L], Nonempty (List (Prod OAI.NumberTheory.EffectiveVojta.EqPatch L)) := by
  exact (fun {L : Type} [inst : Nonempty L] ↦ @instNonemptyOfMonad List (Prod OAI.NumberTheory.EffectiveVojta.EqPatch L) List.instMonad (@instNonemptyProd OAI.NumberTheory.EffectiveVojta.EqPatch L (@instNonemptyProd Nat (List OAI.NumberTheory.EffectiveVojta.Poly) ecaux6275_0 (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.Poly List.instMonad (@instNonemptyOfMonad List (Prod (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad (@instNonemptyProd (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad List Nat List.instMonad ecaux6275_0) (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad (@instNonemptyProd Int Nat (@instNonemptyOfInhabited Int Int.instInhabited) ecaux6275_0)))))) inst))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem OAI.EcAux.ecaux_7a5ff41da0 : ∀ {L : Type} [Nonempty L], Nonempty (Prod OAI.NumberTheory.EffectiveVojta.Coeff (List (Prod OAI.NumberTheory.EffectiveVojta.EqPatch L))) := by
  exact (fun {L : Type} [inst : Nonempty L] ↦ @instNonemptyProd OAI.NumberTheory.EffectiveVojta.Coeff (List (Prod OAI.NumberTheory.EffectiveVojta.EqPatch L)) ecaux87800_1 (@instNonemptyOfMonad List (Prod OAI.NumberTheory.EffectiveVojta.EqPatch L) List.instMonad (@instNonemptyProd OAI.NumberTheory.EffectiveVojta.EqPatch L (@instNonemptyProd Nat (List OAI.NumberTheory.EffectiveVojta.Poly) ecaux87800_0 (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.Poly List.instMonad (@instNonemptyOfMonad List (Prod (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad (@instNonemptyProd (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad List Nat List.instMonad ecaux87800_0) ecaux87800_1)))) inst)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem OAI.EcAux.ecaux_59fe2dc9d4 : Nonempty (Prod Nat OAI.NumberTheory.EffectiveVojta.Poly) := by
  exact (@instNonemptyProd Nat OAI.NumberTheory.EffectiveVojta.Poly ecaux1482_0 (@instNonemptyOfMonad List (Prod (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad (@instNonemptyProd (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad List Nat List.instMonad ecaux1482_0) (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad (@instNonemptyProd Int Nat (@instNonemptyOfInhabited Int Int.instInhabited) ecaux1482_0)))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem OAI.EcAux.ecaux_04ffc7dea7 : ∀ {L : Type} [Nonempty L], Nonempty (Prod OAI.NumberTheory.EffectiveVojta.EqPatch L) := by
  exact (fun {L : Type} [inst : Nonempty L] ↦ @instNonemptyProd OAI.NumberTheory.EffectiveVojta.EqPatch L (@instNonemptyProd Nat (List OAI.NumberTheory.EffectiveVojta.Poly) ecaux80276_0 (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.Poly List.instMonad (@instNonemptyOfMonad List (Prod (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad (@instNonemptyProd (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad List Nat List.instMonad ecaux80276_0) (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad (@instNonemptyProd Int Nat (@instNonemptyOfInhabited Int Int.instInhabited) ecaux80276_0)))))) inst)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem OAI.EcAux.ecaux_0b14131b9d : Nonempty (Prod Nat (List OAI.NumberTheory.EffectiveVojta.Poly)) := by
  exact (@instNonemptyProd Nat (List OAI.NumberTheory.EffectiveVojta.Poly) ecaux16724_0 (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.Poly List.instMonad (@instNonemptyOfMonad List (Prod (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad (@instNonemptyProd (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad List Nat List.instMonad ecaux16724_0) (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad (@instNonemptyProd Int Nat (@instNonemptyOfInhabited Int Int.instInhabited) ecaux16724_0))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem OAI.EcAux.ecaux_7eb238c356 : Nonempty (List OAI.NumberTheory.EffectiveVojta.Poly) := by
  exact (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.Poly List.instMonad (@instNonemptyOfMonad List (Prod (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad (@instNonemptyProd (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad List Nat List.instMonad ecaux73389_0) (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad (@instNonemptyProd Int Nat (@instNonemptyOfInhabited Int Int.instInhabited) ecaux73389_0)))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem OAI.EcAux.ecaux_992a4b0304 : Nonempty (List (Prod (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) := by
  exact (@instNonemptyOfMonad List (Prod (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad (@instNonemptyProd (List Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad List Nat List.instMonad ecaux83426_0) (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad (@instNonemptyProd Int Nat (@instNonemptyOfInhabited Int Int.instInhabited) ecaux83426_0))))

end
end


