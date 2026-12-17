-- Prove2me | Definitions.hex_b6.hex_8b.Def_OAIQ844VE490
-- name    : OAIQ844VE490
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:34:22.38113+00:00
-- url     : https://prove2.me/theorems/b68be5eb-0f50-565b-ab42-1b1d0337ce74
-- title:
--   Definitions bundle OAIQ844VE490 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 268 declarations of OpenAI's Lean: 243 definitions and 25 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_384`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_385`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_386`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_387`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_391`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_394`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_398`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_399`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_400`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_403`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_406`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_411`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_412`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_413`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_414`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_417`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_423`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_425`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_426`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec92219_1969_1_427`, `OAI.NumberTheory.EffectiveVojta.Algorithm.generic`, `OAI.NumberTheory.EffectiveVojta.Algorithm.request`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_93`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_1209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_1210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_13`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_136` and 203 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Algorithm_GenericContradiction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Algorithm/GenericContradiction.lean), [`EffectiveVojta_Algorithm_ProofSearch`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Algorithm/ProofSearch.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE451`, `OAIQ844VE486` and `OAIQ844VE487` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE496`, `OAIQ844VE497`, `OAIQ844VE498`, `OAIQ844VE499`, `OAIQ844VE500` and `OAIQ844VE501`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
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
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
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
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Polynomial.Norm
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
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.LinearAlgebra.Span.TensorProduct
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
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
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
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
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
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_f0.hex_b4.Def_OAIQ844VE451
import Definitions.hex_64.hex_30.Def_OAIQ844VE486
import Definitions.hex_75.hex_13.Def_OAIQ844VE487

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Algorithm_GenericContradiction
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Excluding violations at the generic point

The height and contact tests give the local costs for the inequality
at the generic point. The resulting contradiction verifies the
termination criterion for the search for an exceptional equation.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

open ManySortedModel

set_option synthInstance.maxSize 12288

attribute [local instance] Problem.integral Problem.proper Problem.smooth Problem.proper_f

@[reducible, expose] noncomputable def ec92219_1969_1_384 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf] {K : Type} [inst_2 : Field.{0} K] [inst_3 : @Algebra.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2))} {L : AlgebraicGeometry.Scheme.Modules.{0} X} {f : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0}
    (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) Y X} [@AlgebraicGeometry.IsProper.{0} Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing.{0} K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M
    (ec92219_1969_1_383 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt.{0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} K inst_2) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))) inst_3)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X)))))
    (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec92219_1969_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing.{0} K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_376 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_378 M (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@ec92219_1969_1_380 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_381 M (ec92219_1969_1_373 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1)))) (ec92219_1969_1_377 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf (ec92219_1969_1_52 M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (ec92219_1969_1_379 M (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@RingHom.instFunLike.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2))))
    (ec92219_1969_1_379 M (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))) inst_3) α) (ec92219_1969_1_369 M (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing.{0} K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_376 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_378 M (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@ec92219_1969_1_380 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_381 M (ec92219_1969_1_373 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1)))) (ec92219_1969_1_377 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field
    (ec92219_1969_1_383 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) f y) L h) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf] {k : Type} [inst_2 : Field.{0} k] [inst_3 : @NumberField.{0} k inst_2] [inst_4 : @Algebra.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))))] {X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2))} {D : Set.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X)))))} {t : @OAI.NumberTheory.EffectiveVojta.Contact k inst_2 inst_3 X π D} {α : k} {a : @OAI.NumberTheory.EffectiveVojta.Patch X k (@Field.toCommRing.{0} k inst_2) π} {d : OAI.NumberTheory.EffectiveVojta.ContactCode}, @OAI.NumberTheory.EffectiveVojta.Contact.Presented k inst_2 inst_3 X π D t α a d → ∀ (x : @AlgebraicGeometry.Scheme.pt.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) π x) (@AlgebraicGeometry.Sp.pt.{0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} k inst_2) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))) inst_4)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X)
    (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec92219_1969_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X k (@Field.toCommRing.{0} k inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_376 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_378 M (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@ec92219_1969_1_380 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_381 M (ec92219_1969_1_373 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1)))) (ec92219_1969_1_377 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field
    (ec92219_1969_1_383 M inst_1))))) x) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.contactReading.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf (ec92219_1969_1_51 M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (ec92219_1969_1_379 M (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))))) k (fun (x : k) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@RingHom.instFunLike.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (ec92219_1969_1_379 M (ec92219_1969_1_382 M
    (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))) inst_4) α) (ec92219_1969_1_369 M (@OAI.NumberTheory.EffectiveVojta.Patch.coord X k (@Field.toCommRing.{0} k inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_376 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_378 M (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@ec92219_1969_1_380 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_381 M (ec92219_1969_1_373 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1)))) (ec92219_1969_1_377 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field
    (ec92219_1969_1_383 M inst_1))))) x)) h → @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) fun (c : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) ↦ And (@OAI.NumberTheory.EffectiveVojta.Geometry.ContactCost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst_1 X x D c) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) h (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf c))) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf], And
    (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.Violations (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf] {K : Type} [inst_2 : Field.{0} K] [inst_3 : @Algebra.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2))} {L : AlgebraicGeometry.Scheme.Modules.{0} X} {f : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0}
    (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) Y X} [@AlgebraicGeometry.IsProper.{0} Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing.{0} K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M
    (ec92219_1969_1_383 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt.{0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} K inst_2) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))) inst_3)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X)))))
    (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec92219_1969_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing.{0} K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_376 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_378 M (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@ec92219_1969_1_380 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_381 M (ec92219_1969_1_373 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1)))) (ec92219_1969_1_377 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf (ec92219_1969_1_52 M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (ec92219_1969_1_379 M (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@RingHom.instFunLike.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2))))
    (ec92219_1969_1_379 M (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))) inst_3) α) (ec92219_1969_1_369 M (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing.{0} K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_376 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_378 M (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@ec92219_1969_1_380 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_381 M (ec92219_1969_1_373 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1)))) (ec92219_1969_1_377 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field
    (ec92219_1969_1_383 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) f y) L h) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf] {k : Type} [inst_2 : Field.{0} k] [inst_3 : @NumberField.{0} k inst_2] [inst_4 : @Algebra.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))))] {X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2))} {D : Set.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X)))))} {t : @OAI.NumberTheory.EffectiveVojta.Contact k inst_2 inst_3 X π D} {α : k} {a : @OAI.NumberTheory.EffectiveVojta.Patch X k (@Field.toCommRing.{0} k inst_2) π} {d : OAI.NumberTheory.EffectiveVojta.ContactCode}, @OAI.NumberTheory.EffectiveVojta.Contact.Presented k inst_2 inst_3 X π D t α a d → ∀ (x : @AlgebraicGeometry.Scheme.pt.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) π x) (@AlgebraicGeometry.Sp.pt.{0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} k inst_2) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))) inst_4)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X)
    (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec92219_1969_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X k (@Field.toCommRing.{0} k inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_376 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_378 M (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@ec92219_1969_1_380 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_381 M (ec92219_1969_1_373 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1)))) (ec92219_1969_1_377 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field
    (ec92219_1969_1_383 M inst_1))))) x) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.contactReading.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf (ec92219_1969_1_51 M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (ec92219_1969_1_379 M (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))))) k (fun (x : k) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@RingHom.instFunLike.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (ec92219_1969_1_379 M (ec92219_1969_1_382 M
    (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_382 M (ec92219_1969_1_372 M inst ec92219_1969_1_30 (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))))) inst_4) α) (ec92219_1969_1_369 M (@OAI.NumberTheory.EffectiveVojta.Patch.coord X k (@Field.toCommRing.{0} k inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_376 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_378 M (ec92219_1969_1_375 M (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1)))) (@ec92219_1969_1_380 M (ec92219_1969_1_371 M inst ec92219_1969_1_26 (ec92219_1969_1_374 M (ec92219_1969_1_383 M inst_1))) (ec92219_1969_1_381 M (ec92219_1969_1_373 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_383 M inst_1)))) (ec92219_1969_1_377 M (ec92219_1969_1_370 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field
    (ec92219_1969_1_383 M inst_1))))) x)) h → @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) fun (c : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) ↦ And (@OAI.NumberTheory.EffectiveVojta.Geometry.ContactCost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst_1 X x D c) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) h (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf c))) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf], And
    (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M) OAI.NumberTheory.EffectiveVojta.Algorithm.violations ec92219_1969_1_368

@[reducible, expose] noncomputable def ec92219_1969_1_385 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort inst → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible, expose] noncomputable def ec92219_1969_1_386 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort inst → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible, expose] noncomputable def ec92219_1969_1_387 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort inst → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

theorem ec92219_1969_1_388 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_30 → Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_30

theorem ec92219_1969_1_389 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field c) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field

theorem ec92219_1969_1_390 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)), Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)))) → @IsLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ValuationRing.isLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

@[reducible, expose] noncomputable def ec92219_1969_1_391 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) → Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_392 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)), @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_393 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) {inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)} {inst_1 : @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst))}, @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst inst_1 → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)))) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ValuationRing.toPreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

@[reducible, expose] noncomputable def ec92219_1969_1_394 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_395 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_26 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (ec92219_1969_1_26 c) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_26

theorem ec92219_1969_1_396 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)), @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst) (@instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ValuationRing.of_field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_397 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf

@[reducible, expose] noncomputable def ec92219_1969_1_398 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort inst → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible, expose] noncomputable def ec92219_1969_1_399 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort inst → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible, expose] noncomputable def ec92219_1969_1_400 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort inst → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

theorem ec92219_1969_1_401 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field c) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field

theorem ec92219_1969_1_402 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_26 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (ec92219_1969_1_26 c) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_26

@[reducible, expose] noncomputable def ec92219_1969_1_403 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_404 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) {inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)} {inst_1 : @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst))}, @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst inst_1 → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)))) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ValuationRing.toPreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_405 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)), Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)))) → @IsLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ValuationRing.isLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

@[reducible, expose] noncomputable def ec92219_1969_1_406 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) → Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_407 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_30 → Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_30

theorem ec92219_1969_1_408 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)), @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst) (@instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ValuationRing.of_field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_409 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)), @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_410 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf

@[reducible, expose] noncomputable def ec92219_1969_1_411 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf] {k : Type} [inst_2 : Field.{0} k] [inst_3 : @NumberField.{0} k inst_2] [inst_4 : @Algebra.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))))] {X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2))} {D : Set.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X)))))} {t : @OAI.NumberTheory.EffectiveVojta.Contact k inst_2 inst_3 X π D} {α : k} {a : @OAI.NumberTheory.EffectiveVojta.Patch X k (@Field.toCommRing.{0} k inst_2) π} {d : OAI.NumberTheory.EffectiveVojta.ContactCode}, @OAI.NumberTheory.EffectiveVojta.Contact.Presented k inst_2 inst_3 X π D t α a d → ∀ (x : @AlgebraicGeometry.Scheme.pt.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) π x) (@AlgebraicGeometry.Sp.pt.{0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} k inst_2) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))))) inst_4)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec92219_1969_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X k (@Field.toCommRing.{0} k inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_405 M (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_407 M (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))) (@ec92219_1969_1_404 M (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_409 M (ec92219_1969_1_406 M (ec92219_1969_1_398 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_410 M inst_1)))) (ec92219_1969_1_408 M (ec92219_1969_1_398 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_410 M inst_1))))) x) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.contactReading.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf (ec92219_1969_1_51 M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))))))) k (fun (x : k) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@RingHom.instFunLike.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))))))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))))) inst_4) α) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort (@OAI.NumberTheory.EffectiveVojta.Patch.coord X k (@Field.toCommRing.{0} k inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_405 M (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_407 M (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))) (@ec92219_1969_1_404 M (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_409 M (ec92219_1969_1_406 M (ec92219_1969_1_398 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_410 M inst_1)))) (ec92219_1969_1_408 M (ec92219_1969_1_398 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_410 M inst_1))))) x)) h → @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) fun (c : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) ↦ And (@OAI.NumberTheory.EffectiveVojta.Geometry.ContactCost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst_1 X x D c) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) h (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf c))) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf] {K : Type} [inst_2 : Field.{0} K] [inst_3 : @Algebra.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec92219_1969_1_394 M (ec92219_1969_1_386 M inst ec92219_1969_1_30 (ec92219_1969_1_395 M (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2))} {L : AlgebraicGeometry.Scheme.Modules.{0} X} {f : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0}
    (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) Y X} [@AlgebraicGeometry.IsProper.{0} Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing.{0} K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M
    (ec92219_1969_1_397 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt.{0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} K inst_2) (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec92219_1969_1_394 M (ec92219_1969_1_386 M inst ec92219_1969_1_30 (ec92219_1969_1_395 M (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))))) inst_3)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X)))))
    (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec92219_1969_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing.{0} K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) (ec92219_1969_1_390 M (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) (ec92219_1969_1_388 M (ec92219_1969_1_395 M (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1)))) (@ec92219_1969_1_393 M (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) (ec92219_1969_1_392 M (ec92219_1969_1_391 M (ec92219_1969_1_385 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_397 M inst_1)))) (ec92219_1969_1_396 M (ec92219_1969_1_385 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_397 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf (ec92219_1969_1_52 M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_394 M (ec92219_1969_1_386 M inst ec92219_1969_1_30 (ec92219_1969_1_395 M (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@RingHom.instFunLike.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_394 M (ec92219_1969_1_386 M inst ec92219_1969_1_30 (ec92219_1969_1_395 M (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))))))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec92219_1969_1_394 M (ec92219_1969_1_386 M inst ec92219_1969_1_30 (ec92219_1969_1_395 M (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))))) inst_3) α) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing.{0} K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) (ec92219_1969_1_390 M (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1)))
    (ec92219_1969_1_388 M (ec92219_1969_1_395 M (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1)))) (@ec92219_1969_1_393 M (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) (ec92219_1969_1_392 M (ec92219_1969_1_391 M (ec92219_1969_1_385 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_397 M inst_1)))) (ec92219_1969_1_396 M (ec92219_1969_1_385 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_397 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_387 M inst ec92219_1969_1_26 (ec92219_1969_1_389 M (ec92219_1969_1_397 M inst_1))) f y) L h) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦
    (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf] {k : Type} [inst_2 : Field.{0} k] [inst_3 : @NumberField.{0} k inst_2] [inst_4 : @Algebra.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))))] {X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2))} {D : Set.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X)))))} {t : @OAI.NumberTheory.EffectiveVojta.Contact k inst_2 inst_3 X π D} {α : k} {a : @OAI.NumberTheory.EffectiveVojta.Patch X k (@Field.toCommRing.{0} k inst_2) π} {d : OAI.NumberTheory.EffectiveVojta.ContactCode}, @OAI.NumberTheory.EffectiveVojta.Contact.Presented k inst_2 inst_3 X π D t α a d → ∀
    (x : @AlgebraicGeometry.Scheme.pt.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) π x) (@AlgebraicGeometry.Sp.pt.{0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} k inst_2) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))))) inst_4)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec92219_1969_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X k (@Field.toCommRing.{0} k inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_405 M (ec92219_1969_1_399 M inst ec92219_1969_1_26
    (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_407 M (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))) (@ec92219_1969_1_404 M (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_409 M (ec92219_1969_1_406 M (ec92219_1969_1_398 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_410 M inst_1)))) (ec92219_1969_1_408 M (ec92219_1969_1_398 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_410 M inst_1))))) x) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.contactReading.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf (ec92219_1969_1_51 M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)
    (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))))))) k (fun (x : k) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@RingHom.instFunLike.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))))))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_403 M (ec92219_1969_1_400 M inst ec92219_1969_1_30 (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))))) inst_4) α) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort
    (@OAI.NumberTheory.EffectiveVojta.Patch.coord X k (@Field.toCommRing.{0} k inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_405 M (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_407 M (ec92219_1969_1_402 M (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1)))) (@ec92219_1969_1_404 M (ec92219_1969_1_399 M inst ec92219_1969_1_26 (ec92219_1969_1_401 M (ec92219_1969_1_410 M inst_1))) (ec92219_1969_1_409 M (ec92219_1969_1_406 M (ec92219_1969_1_398 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_410 M inst_1)))) (ec92219_1969_1_408 M (ec92219_1969_1_398 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_410 M inst_1))))) x)) h → @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) fun (c : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) ↦ And
    (@OAI.NumberTheory.EffectiveVojta.Geometry.ContactCost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst_1 X x D c) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) h (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf c))) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M) (@OAI.NumberTheory.EffectiveVojta.HeightReading.shadow.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) ec92219_1969_1_384

@[reducible, expose] noncomputable def ec92219_1969_1_412 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort inst → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible, expose] noncomputable def ec92219_1969_1_413 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort inst → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible, expose] noncomputable def ec92219_1969_1_414 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort inst → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

theorem ec92219_1969_1_415 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_26 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (ec92219_1969_1_26 c) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_26

theorem ec92219_1969_1_416 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)), Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)))) → @IsLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ValuationRing.isLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

@[reducible, expose] noncomputable def ec92219_1969_1_417 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_418 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)), @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst) (@instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ValuationRing.of_field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_419 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field c) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field

theorem ec92219_1969_1_420 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) {inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)} {inst_1 : @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst))}, @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst inst_1 → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)))) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ValuationRing.toPreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_421 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_30 → Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec92219_1969_1_30

theorem ec92219_1969_1_422 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)), @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) inst)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

@[reducible, expose] noncomputable def ec92219_1969_1_423 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) → Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort)

theorem ec92219_1969_1_424 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf

@[reducible, expose] noncomputable def ec92219_1969_1_425 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf] {k : Type} [inst_2 : Field.{0} k] [inst_3 : @NumberField.{0} k inst_2] [inst_4 : @Algebra.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_417 M (ec92219_1969_1_413 M inst ec92219_1969_1_30 (ec92219_1969_1_415 M (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1)))))] {X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2))} {D : Set.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X)))))} {t : @OAI.NumberTheory.EffectiveVojta.Contact k inst_2 inst_3 X π D} {α : k} {a : @OAI.NumberTheory.EffectiveVojta.Patch X k (@Field.toCommRing.{0} k inst_2) π} {d : OAI.NumberTheory.EffectiveVojta.ContactCode}, @OAI.NumberTheory.EffectiveVojta.Contact.Presented k inst_2 inst_3 X π D t α a d → ∀ (x : @AlgebraicGeometry.Scheme.pt.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} k (@Field.toCommRing.{0} k inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))) π x) (@AlgebraicGeometry.Sp.pt.{0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Field.toCommRing.{0} k inst_2) (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_417 M (ec92219_1969_1_413 M inst ec92219_1969_1_30 (ec92219_1969_1_415 M (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))))) inst_4)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec92219_1969_1_0 (ec92219_1969_1_14 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec92219_1969_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X k (@Field.toCommRing.{0} k inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))) (ec92219_1969_1_416 M (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))) (ec92219_1969_1_421 M (ec92219_1969_1_415 M (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1)))) (@ec92219_1969_1_420 M (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))) (ec92219_1969_1_422 M (ec92219_1969_1_423 M (ec92219_1969_1_414 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_424 M inst_1)))) (ec92219_1969_1_418 M (ec92219_1969_1_414 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_424 M inst_1))))) x) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.contactReading.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf (ec92219_1969_1_51 M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_417 M (ec92219_1969_1_413 M inst ec92219_1969_1_30 (ec92219_1969_1_415 M (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))))))) k (fun (x : k) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@RingHom.instFunLike.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semiring.toNonAssocSemiring.{0} k (@CommSemiring.toSemiring.{0} k (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_417 M (ec92219_1969_1_413 M inst ec92219_1969_1_30 (ec92219_1969_1_415 M (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))))))) (@Algebra.algebraMap.{0, 0} k (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (@Semifield.toCommSemiring.{0} k (@Field.toSemifield.{0} k inst_2)) (ec92219_1969_1_417 M (ec92219_1969_1_413 M inst ec92219_1969_1_30 (ec92219_1969_1_415 M (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))))) inst_4) α) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort (@OAI.NumberTheory.EffectiveVojta.Patch.coord X k (@Field.toCommRing.{0} k inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort) (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))) (ec92219_1969_1_416 M (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))) (ec92219_1969_1_421 M (ec92219_1969_1_415 M (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1)))) (@ec92219_1969_1_420 M (ec92219_1969_1_412 M inst ec92219_1969_1_26 (ec92219_1969_1_419 M (ec92219_1969_1_424 M inst_1))) (ec92219_1969_1_422 M (ec92219_1969_1_423 M (ec92219_1969_1_414 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_424 M inst_1)))) (ec92219_1969_1_418 M (ec92219_1969_1_414 M inst OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (ec92219_1969_1_424 M inst_1))))) x)) h → @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) fun (c : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) ↦ And (@OAI.NumberTheory.EffectiveVojta.Geometry.ContactCost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst_1 X x D c) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) h (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf c))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M) (@OAI.NumberTheory.EffectiveVojta.ContactReading.shadow.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) ec92219_1969_1_411

@[reducible, expose] noncomputable def ec92219_1969_1_426 :
    OAI.NumberTheory.EffectiveVojta.Transfer.ArithmeticEvent.{1} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M :=
  fun (h : OAI.NumberTheory.EffectiveVojta.Transfer.ArithmeticEvent.{1}) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf inst inst_1)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M) (@h OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) ec92219_1969_1_425

@[reducible, expose] noncomputable def ec92219_1969_1_427 :
    OAI.NumberTheory.EffectiveVojta.Transfer.ArithmeticEvent.{1} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M :=
  fun (h : OAI.NumberTheory.EffectiveVojta.Transfer.ArithmeticEvent.{1}) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Generic M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.nf.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf) (ec92219_1969_1_426 h)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The same event rules out violations for every choice of problem parameters. -/
def generic (h : Transfer.ArithmeticEvent.{1}) : Event Generic := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated OAI.NumberTheory.EffectiveVojta.Algorithm.World M) OAI.NumberTheory.EffectiveVojta.Algorithm.Generic (OAI.NumberTheory.EffectiveVojta.ManySortedModel.saturated OAI.NumberTheory.EffectiveVojta.Algorithm.World) (ec92219_1969_1_427 h))

theorem promise {i} (hi : Promise i) :
    task.Promise Generic i := by
  obtain ⟨P, α, u, m, hu, hm, rfl⟩ := hi
  obtain ⟨p, hp, hne⟩ := P.nonempty
  obtain ⟨⟨q, r⟩, hq, hr⟩ := hu.mem hp
  have he : 0 < u.2.2.val := hu.2.2.1.symm ▸ P.eps_pos
  exact ⟨q, r, hq, P.K, inferInstance, inferInstance, P.X, inferInstance, P.π, inferInstance,
    p, α, hu.1, hr.1, hne, fun _ _ _ h _ => h P hp hr _ he hm⟩

end OAI.NumberTheory.EffectiveVojta.Algorithm
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Algorithm_ProofSearch
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric criterion for proof search

`Algorithm.request` constructs a uniform search request from the arithmetic
Jacobian bound. `Algorithm.verified_of_sound` turns a sound partial recursive
search satisfying this request into the two solvers.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

-- Quotation validity contributes a large tree of instances.
set_option synthInstance.maxSize 12288 in
/-- Proof search request for both algorithms. -/
noncomputable def request (h : Transfer.ArithmeticEvent.{1}) :
    ManySortedModel.Request Promise Reject :=
  let r := task.ready (generic h)
  ⟨r.U, r.evt, fun i hi => r.ready i (promise hi)⟩

end OAI.NumberTheory.EffectiveVojta.Algorithm
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_4825_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec85815_4825_1_20

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_8

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_22

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_42

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_64

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) (nat_lit 1) ec85815_4825_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 297260156))

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_70

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_86

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) (nat_lit 1) ec85815_4825_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 480043216400))

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec85815_4825_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) (nat_lit 1) ec85815_4825_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2606355472304291448))

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_90

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_112

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_109

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_110

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_116

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_117

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_122

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_121

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_120

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_13 ec85815_4825_1_28 ec85815_4825_1_98

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_8 ec85815_4825_1_32 ec85815_4825_1_92

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) ec85815_4825_1_22 ec85815_4825_1_53 ec85815_4825_1_84

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_135

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_128

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_129

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_148

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_180 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_168 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_175

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_186 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_63 (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_171

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_191 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4825_1_63 ec85815_4825_1_127 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4825_1_63 ec85815_4825_1_134 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_194 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_4825_1_63 (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_182

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_186 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_187

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_201 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_4825_1_191 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_206 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_63 (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_207 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_201 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_199

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_210 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_194 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_196

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_213 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_206 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_209

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4825_1_87 (ec85815_4825_1_43 P) ec85815_4825_1_131

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_211

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_220 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4825_1_63 (ec85815_4825_1_43 P) ec85815_4825_1_151

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_221 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_4825_1_217 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_214

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_218

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_228 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_221 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_225

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_224

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_232

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_229

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_235

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_4825_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec85815_4825_1_4 ec85815_4825_1_177 ec85815_4825_1_95

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_233

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_242

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_237

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_243

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_244

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_245

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_246

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_36 ec85815_4825_1_149 ec85815_4825_1_136

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_42 ec85815_4825_1_149 ec85815_4825_1_140

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) ec85815_4825_1_44 ec85815_4825_1_149 ec85815_4825_1_144

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_260 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_251

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_271 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec85815_4825_1_250 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_267

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_280

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_291 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_63 (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_286

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_301 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_291 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_69 ec85815_4825_1_26 ec85815_4825_1_255

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_83 ec85815_4825_1_31 ec85815_4825_1_303

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_368 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec85815_4825_1_20) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec85815_4825_1_20 (ec85815_4825_1_145 f) (ec85815_4825_1_271 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_64) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_64 ec85815_4825_1_177 ec85815_4825_1_256

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) ec85815_4825_1_70 ec85815_4825_1_181 ec85815_4825_1_259

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_387 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4825_1_40 (ec85815_4825_1_368 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_409 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_63 (ec85815_4825_1_291 P C f) (ec85815_4825_1_186 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_417 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_409 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_420 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_78 (ec85815_4825_1_34 P) ec85815_4825_1_378

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_426 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_86) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) ec85815_4825_1_86 (ec85815_4825_1_67 P) ec85815_4825_1_385

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_90) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_90 (ec85815_4825_1_141 P) ec85815_4825_1_362

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_450 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_94 (ec85815_4825_1_6 P) (ec85815_4825_1_420 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_459 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) ec85815_4825_1_89 (ec85815_4825_1_48 P) (ec85815_4825_1_426 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_466 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_112 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4825_1_442 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_478 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) ec85815_4825_1_110 ec85815_4825_1_28 (ec85815_4825_1_459 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_488 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_115 ec85815_4825_1_32 (ec85815_4825_1_466 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_496 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_109) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_109 (ec85815_4825_1_180 P) (ec85815_4825_1_450 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_524 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_117) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) ec85815_4825_1_117 (ec85815_4825_1_150 P) (ec85815_4825_1_478 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_542 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_121 (ec85815_4825_1_186 P f) (ec85815_4825_1_488 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_543 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_116) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_116 (ec85815_4825_1_162 P) (ec85815_4825_1_496 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_545 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_122) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) ec85815_4825_1_122 ec85815_4825_1_26 (ec85815_4825_1_524 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_558 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 297260156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 297260156) ec85815_4825_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 297260156) ec85815_4825_1_128 ec85815_4825_1_31 (ec85815_4825_1_545 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_563 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_129 (ec85815_4825_1_192 P) (ec85815_4825_1_542 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_565 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_120 (ec85815_4825_1_210 P C) (ec85815_4825_1_543 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 297260156) ec85815_4825_1_147 (ec85815_4825_1_558 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_593 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_135) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_135 (ec85815_4825_1_123 P) (ec85815_4825_1_565 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_595 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_148 (ec85815_4825_1_156 P) (ec85815_4825_1_563 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_601 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_146) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_146 (ec85815_4825_1_77 P C) (ec85815_4825_1_593 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_603 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_163 (ec85815_4825_1_48 P) (ec85815_4825_1_595 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_616 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_167 (ec85815_4825_1_213 P C f) (ec85815_4825_1_601 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_617 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_171 (ec85815_4825_1_207 P) (ec85815_4825_1_603 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_621 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_175) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_175 (ec85815_4825_1_138 f) (ec85815_4825_1_616 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_622 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_187) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_187 (ec85815_4825_1_191 P) (ec85815_4825_1_617 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_625 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_182 (ec85815_4825_1_61 P C) (ec85815_4825_1_621 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_631 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_199) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_199 (ec85815_4825_1_228 P) (ec85815_4825_1_622 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_634 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_209 (ec85815_4825_1_220 P) (ec85815_4825_1_631 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_638 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_196 (ec85815_4825_1_417 P C f) (ec85815_4825_1_625 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_642 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_214 (ec85815_4825_1_197 P f) (ec85815_4825_1_634 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_643 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_211 (ec85815_4825_1_301 P C f) (ec85815_4825_1_638 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_224 (ec85815_4825_1_139 f) (ec85815_4825_1_642 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_232 (ec85815_4825_1_29 P) (ec85815_4825_1_644 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_647 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_218) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_218 (ec85815_4825_1_197 P f) (ec85815_4825_1_643 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_651 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_233) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_233 (ec85815_4825_1_43 P) (ec85815_4825_1_646 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_652 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_225) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_225 (ec85815_4825_1_142 P) (ec85815_4825_1_647 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_653 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_242) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_242 (ec85815_4825_1_14 f) (ec85815_4825_1_651 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_655 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_229 (ec85815_4825_1_85 P) (ec85815_4825_1_652 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_656 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_235 (ec85815_4825_1_29 P) (ec85815_4825_1_655 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_657 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_243) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_243 ec85815_4825_1_181 (ec85815_4825_1_653 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_659 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_237 (ec85815_4825_1_14 f) (ec85815_4825_1_656 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_661 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) ec85815_4825_1_245) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) ec85815_4825_1_245 (ec85815_4825_1_67 P) (ec85815_4825_1_657 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_678 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_244 (ec85815_4825_1_261 f) (ec85815_4825_1_659 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_679 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_246 (ec85815_4825_1_139 f) (ec85815_4825_1_678 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_680 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_251) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_251 (ec85815_4825_1_56 P) (ec85815_4825_1_679 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_683 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_264 (ec85815_4825_1_161 f) (ec85815_4825_1_680 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_684 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_267 ec85815_4825_1_27 (ec85815_4825_1_683 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_686 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_275) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_275 (ec85815_4825_1_137 f) (ec85815_4825_1_684 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_690 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_280) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_280 ec85815_4825_1_26 (ec85815_4825_1_686 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_691 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) ec85815_4825_1_286) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) ec85815_4825_1_286 ec85815_4825_1_30 (ec85815_4825_1_690 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_697 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_1209 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_409 P C f

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_1210 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_206 P C f

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_4 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_5068_1_8

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_4 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_5068_1_2

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_24 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_3

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_5068_1_6

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_22

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_24 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_26

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_42

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_55

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) (nat_lit 1) ec85815_5068_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39106433844172))

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec85815_5068_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_71 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_67 (ec85815_5068_1_4 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_84 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_71 P ec85815_5068_1_23

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_86 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_71 P ec85815_5068_1_21

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_3 ec85815_5068_1_14 ec85815_5068_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_91 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_67 (ec85815_5068_1_24 P) ec85815_5068_1_25

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_92 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_86 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_95 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_84 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_11 (ec85815_5068_1_86 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_98 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec85815_5068_1_75 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_100 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_1 (ec85815_5068_1_84 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_91 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5068_1_97 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_100 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_102 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_51 (ec85815_5068_1_11 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec85815_5068_1_20 (@Nat.instNeZeroSucc ec85815_5068_1_25))))

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_117 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5068_1_116 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_51 ec85815_5068_1_38 (ec85815_5068_1_84 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_39 ec85815_5068_1_38 (ec85815_5068_1_100 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_122 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_120 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_1 (ec85815_5068_1_119 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_125 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_123 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_5068_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec85815_5068_1_6 ec85815_5068_1_106 ec85815_5068_1_63

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_131 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_104 f (ec85815_5068_1_91 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_26 ec85815_5068_1_90 ec85815_5068_1_88

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_140 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_39 ec85815_5068_1_82 (ec85815_5068_1_91 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_5068_1_131 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_145 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_140 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec85815_5068_1_131 P f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_149 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_39 (ec85815_5068_1_140 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_162 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5068_1_149 P ec85815_5068_1_38

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_42 (ec85815_5068_1_19 P) ec85815_5068_1_137

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_149 P (ec85815_5068_1_76 f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_183 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_5068_1_2) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec85815_5068_1_2 (ec85815_5068_1_132 f) (ec85815_5068_1_98 f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_185 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_181 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_195 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_149 P (ec85815_5068_1_114 f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_220 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_55 (ec85815_5068_1_107 P) (ec85815_5068_1_164 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_238 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_51 (ec85815_5068_1_181 P f) (ec85815_5068_1_119 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_239 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_39 (ec85815_5068_1_181 P f) (ec85815_5068_1_123 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_240 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_239 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_5068_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec85815_5068_1_8 (ec85815_5068_1_181 P f) (ec85815_5068_1_147 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_61 (ec85815_5068_1_97 P) (ec85815_5068_1_220 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
@[reducible] noncomputable def ec27420_3653_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92

omit hy in
@[reducible] noncomputable def ec27420_3653_1_140 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_59

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


