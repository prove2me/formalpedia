-- Prove2me | Definitions.hex_55.hex_ec.Def_OAIQ844VE140
-- name    : OAIQ844VE140
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:38:35.734876+00:00
-- url     : https://prove2.me/theorems/55ecd6f7-30a6-5b69-9710-f8c26137538d
-- title:
--   Definitions bundle OAIQ844VE140 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 42 declarations of OpenAI's Lean: 10 definitions, 4 inductive types or structures and 28 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.map`, `OAI.NumberTheory.EffectiveVojta.Source`, `OAI.NumberTheory.EffectiveVojta.Source.Item`, `OAI.NumberTheory.EffectiveVojta.Transfer.Build.Extra`, `OAI.NumberTheory.EffectiveVojta.Transfer.Build.extra`, `OAI.NumberTheory.EffectiveVojta.Transfer.Limit`, `OAI.NumberTheory.EffectiveVojta.Transfer.Limit.scale`, `OAI.NumberTheory.EffectiveVojta.Transfer.Markers`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullLaws`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.full`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.rules`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.towerLaws`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_AffinePresentation`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/AffinePresentation.lean), [`EffectiveVojta_ManySortedModel_FieldHomomorphism`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/FieldHomomorphism.lean), [`EffectiveVojta_ManySortedModel_NumberField`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/NumberField.lean), [`EffectiveVojta_Obstruction_ObstructionOfNetworks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean), [`EffectiveVojta_Transfer_ArithmeticLimit`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/ArithmeticLimit.lean), [`EffectiveVojta_Transfer_ArithmeticLimitData`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/ArithmeticLimitData.lean), [`EffectiveVojta_Transfer_FinitePlaceCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/FinitePlaceCost.lean), [`EffectiveVojta_Transfer_JetTransfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/JetTransfer.lean), [`EffectiveVojta_Transfer_ParameterChoice`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/ParameterChoice.lean), [`EffectiveVojta_Transfer_PrimeMarkers`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/PrimeMarkers.lean), [`EffectiveVojta_Transfer_TransferOfAuxiliaries`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/TransferOfAuxiliaries.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE093`, `OAIQ844VE099`, `OAIQ844VE100`, `OAIQ844VE103`, `OAIQ844VE104`, `OAIQ844VE117` and `OAIQ844VE120` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE162`, `OAIQ844VE163`, `OAIQ844VE164` and `OAIQ844VE165`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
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
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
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
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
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
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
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
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UnitInterval
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_98.hex_fd.Def_OAIQ844VE093
import Definitions.hex_6b.hex_7d.Def_OAIQ844VE099
import Definitions.hex_09.hex_e2.Def_OAIQ844VE100
import Definitions.hex_02.hex_ee.Def_OAIQ844VE103
import Definitions.hex_d0.hex_f9.Def_OAIQ844VE104
import Definitions.hex_67.hex_bd.Def_OAIQ844VE117
import Definitions.hex_1d.hex_21.Def_OAIQ844VE120

section
-- module Solutions.OAIQ844VE.EffectiveVojta_AffinePresentation
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From affine presentations to solver inputs

The compiler is primitive recursive on codes for graph equations, local section
tuples and contact data. Every valid presentation compiles to an encoding of
the same problem. Such presentations exist for every problem.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

/-- Source format: just like `Input`, with more specific payloads.
`ViaHeight` for each height; one of `ModelInput` and `HomInput`
according to the contact version of the problem. -/
abbrev Source :=
  (Coeff × List (EqPatch × ViaHeight × ViaHeight × (ModelInput ⊕ HomInput))) × (ℕ × RatCode)

namespace Source

-- Large product
set_option synthInstance.maxSize 1000

abbrev Item := EqPatch × ViaHeight × ViaHeight × (ModelInput ⊕ HomInput)

end Source

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_NumberField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number field arithmetic in a many-sorted model

The number field laws give a step size at each finite place, a
lattice of finitely supported functions with a monotone linear
functional, the product formula and a ramification estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

variable [M.Basic] [M.NumberFieldTheory K]

/-! ## The vector lattice of costs -/

/-! ## The mean -/

variable {M K}

lemma mean_nonneg {a : M.Cost K} (h : 0 ≤ a) : 0 ≤ M.mean a := by
  simpa only [mean_zero] using M.mean_mono h

open scoped Classical in
omit [M.Basic] in
lemma arch_apply (r : M.R) (v : M.Place K) :
    M.arch K r v = if v.IsInf then r else 0 :=
  (MeanLaws.arch_spec r v).elim iteInduction

open scoped Classical in
omit [M.Basic] in
lemma mask_apply (p : M.ty (K.place ⟶ₛ .prop))
    (a : M.Cost K) (v : M.Place K) :
    M.mask p a v = if p v then a v else 0 :=
  (MeanLaws.mask_spec p a v).elim iteInduction

lemma onSupport_apply (a : M.Cost K) (f) (v) :
    M.onSupport a f v = if a v = 0 then 0 else f v :=
  (MeanLaws.onSupport_spec a f v).elim iteInduction

lemma exists_mask (a b : M.Cost K) :
    ∃ d : M.Cost K, ∀ v, d v = if 0 < b v then a v else 0 := by
  obtain ⟨p, hp⟩ := M.internal_cost_lt 0 b
  exact ⟨M.mask p a, fun v => by simp only [mask_apply, hp, Cost.zero_apply]⟩

/-! ## Logarithms -/

/-! ## Charges -/

namespace Place

variable (v : M.Place K)

lemma step_le_abs_logAbs (x : M.ty K) : M.logAbs x v ≠ 0 → v.step ≤ |M.logAbs x v| :=
  ChargeLaws.step_le v x

end Place

/-! ## Degree and the internal rationals -/

lemma Place.abs_logAbs_le (v : M.Place K) (x) :
    |M.logAbs x v| ≤ M.ofNat (M.degree K) * M.height x :=
  HeightLaws.abs_logAbs_le' v x

variable [M.NumberFieldTheory .rat] (v : M.Place .rat)

omit [M.Basic] in
lemma degree_rat : M.degree .rat = 1 := HeightLaws.degree_rat' (K := .rat)

lemma Place.abs_logAbs_rat_le (x) : |M.logAbs x v| ≤ M.height x := by
  simpa [M.degree_rat] using v.abs_logAbs_le x

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FieldHomomorphism
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of number field

Along an internal homomorphism `f : M.Hom K L`, absolute values
restrict correctly on the map of places, and means are unchanged
by pullback. See also the raw `NFHom` laws.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

namespace Hom

variable {M K L} [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] [M.NFHom K L]
variable (f : M.Hom K L)

/-- The induced homomorphism on fields in the model. -/
def map : M.ty K →+* M.ty L where
  toFun := f
  map_zero' := f.map_zero
  map_add' := f.map_add
  map_one' := f.map_one
  map_mul' := f.map_mul

lemma injective : Function.Injective f := f.map.injective

lemma abv_comap (v : M.Place L) (x : M.ty K) : (f.comap v).abv x = v.abv (f x) :=
  NFHom.value_comap f v x

lemma logAbs_comap (v : M.Place L) (x : M.ty K) : M.logAbs x (f.comap v) = M.logAbs (f x) v := by
  rw [logAbs_apply, logAbs_apply, f.abv_comap]

lemma pull_logAbs (x : M.ty K) : f.pull (M.logAbs x) = M.logAbs (f x) := by
  ext v
  rw [f.pull_apply, f.logAbs_comap]

omit [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] in
lemma logP_comap (v : M.Place L) : (f.comap v).logP = v.logP := by
  simp [Place.logP]

/-! ### Pullback -/

section
omit [M.Basic]

lemma pull_mono {a b} (h : a ≤ b) : f.pull a ≤ f.pull b :=
  Cost.le_iff.mpr fun v => by
    rw [pull_apply, pull_apply]
    exact Cost.le_iff.mp h _

end

end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-target obstruction from transport networks

Polarization and packet realization convert certificates for the distinguished
target into decoding data. A transport network then produces a stage of
polynomial size with residue data at arbitrarily large certificate primes.
For sufficiently large degree this contradicts `ProbeCost.eventually_undecodable`.

Only decoding at the target is required. The price argument needs a nonzero
determinant there and simulation congruences at the helper labels.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC Assembly Decoder Transport Filter Real PrimeTransport ProbeCost
open Fintype (card)

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} (w : Inputs P) (A : Fin P.σ.n → w.Axis → ℤ) {T q : ℕ}

theorem ec91635_4282_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_ArithmeticLimitData
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


/-!
# Arithmetic limit of an internal number field

Places in the many-sorted model give the points of the limiting
measure space.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open _root_.MeasureTheory

universe u

variable {C : Type u}
variable {M : ManySortedModel C} [M.Basic]
variable {N : Fam C} [∀ c, Field (N c)] [∀ c, NumberField (N c)] [M.NumberFieldTheory N]
variable {E : Type} [Field E]

/-- Limiting globally valued field data on an ordinary field `E` represented in an internal number field.

Spots of this globally valued field probe internal places, measuring local costs after
division by a density. Global costs are measured after division by `H`.
-/
structure Limit (H : M.R) (φ : E →+* M.ty N) where
  unlimited : Unlimited H
  V : Type
  [meas : MeasurableSpace V]
  G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E V
  spot : V → M.Place N
  scl : M.Cost N
  scl_nonneg : 0 ≤ scl
  scl_pos (v) : 0 < scl (spot v)
  τ : V → ℝ
  τ_meas : Measurable τ
  τ_eq (v) : st ((spot v).logP / scl (spot v)) = τ v
  val (v) (x : E) :
    ReadAt (scl (spot v)) (M.logAbs (φ x) (spot v)) (Real.log (G.abs v x))
  trivial (x : E) (h : Little H (M.height (φ x))) (v) : G.abs v x ≤ 1
  ctrl (x : E) : Controlled scl (M.logAbs (φ x))
  integral {c} {g : V → ℝ} (hc : Controlled scl c)
    (hg : ∀ v, ReadAt (scl (spot v)) (c (spot v)) (g v)) :
    Integrable g G.μ ∧ ReadAt H (M.mean c) (∫ v, g v ∂G.μ)

attribute [instance] Limit.meas

namespace Limit

variable {H : M.R} {φ : E →+* M.ty N} (ℓ : Limit H φ)

abbrev scale (v : ℓ.V) : M.R := ℓ.scl (ℓ.spot v)

lemma step (v : ℓ.V) (h : 0 < ℓ.τ v) :
    ReadAt (ℓ.scale v) (ℓ.spot v).logP (ℓ.τ v) := by
  refine ⟨ℓ.scl_pos v, (modest_iff_limited_div (ℓ.scl_pos v)).mpr ?_, ℓ.τ_eq v⟩
  exact limited_of_st_ne ((ℓ.τ_eq v).trans_ne h.ne')

lemma exists_read {c} (hc : Controlled ℓ.scl c) :
    ∃ g : ℓ.V → ℝ, ∀ v, ReadAt (ℓ.scale v) (c (ℓ.spot v)) (g v) := by
  refine ⟨_, fun v => ⟨ℓ.scl_pos v, ?_, rfl⟩⟩
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, ?_⟩
  have h := ManySortedModel.Cost.le_iff.mp hn (ℓ.spot v)
  rwa [ManySortedModel.Cost.abs_apply, ManySortedModel.Cost.nsmul_apply] at h

end Limit

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_ArithmeticLimit
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing an arithmetic limit

Instantiate `Loeb.Costs` with the normalized mean on an internal number field,
and apply `exists_globallyValuedField`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel

namespace Build

variable {C : Type*} (M : ManySortedModel C)
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

-- A few additional first-order properties needed for the construction
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def Extra : Prop :=
  (∀ (H : M.R) (c : M.Cost N) (r : M.R),
    M.Internal fun d => c ≤ d ∧ M.mean d / H ≤ r) ∧
  (∃ f : M.ty ((OAI.NumberTheory.EffectiveVojta.Fam.place N ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.real)), ∀ v : M.Place N, f v = v.logP)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def extra : Event fun M : ManySortedModel C => Extra M N := by
  exact (by rename_i ec_h0 ec_h1; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1)
    (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) c) (@Finsupp.instLE (@OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c)) Real Real.instZero Real.instLE) a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom
    (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))
    (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000109000732001360) (instOfNatNat (nat_lit 1000109000732001360)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @HDiv.hDiv (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) (@instHDiv (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) (@DivInvMonoid.toDiv (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instDivInvMonoid)) a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 161775225832663434959261219) (instOfNatNat (nat_lit 161775225832663434959261219)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N x) (ec_h0 x) (ec_h1 x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.cost C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000117000786001435) (instOfNatNat (nat_lit 1000117000786001435)))) fun
    (x : C) ↦ Real.log) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instNatCast n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 471884537153532474366329239) (instOfNatNat (nat_lit 471884537153532474366329239)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.prime (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N x) (ec_h0 x) (ec_h1 x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.place C N ec_h0 ec_h1)))))))))) fun (c : C) ↦ @And.intro (∀ (H : Real) (c_1 : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)) (r : Real), @Exists (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) → Prop) fun (q : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) → Prop) ↦ ∀ (x : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)), Iff (q x) (And (@LE.le (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)) (@Finsupp.instLE (@OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c)
    (ec_h0 c)) Real Real.instZero Real.instLE) c_1 x) (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) x) H) r))) (@Exists (@OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) → Real) fun (f : @OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) → Real) ↦ ∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c)), @Eq Real (f v) (Real.log (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.prime (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) v)))) (fun (x : Real) (x_1 : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)) (x_2 : Real) ↦ @Exists.intro (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) → Prop) (fun (q : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) → Prop) ↦ ∀ (x_3 : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)), Iff (q x_3) (And (@LE.le (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)) (@Finsupp.instLE (@OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c)) Real Real.instZero Real.instLE) x_1 x_3) (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) x_3) x) x_2))) (fun (x_3 : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)) ↦ And (@LE.le (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)) (@Finsupp.instLE (@OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c)) Real Real.instZero Real.instLE) x_1 x_3) (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) x_3) x) x_2)) fun (x_3 : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)) ↦ @Iff.rfl (And (@LE.le (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c)) (@Finsupp.instLE (@OAI.NumberTheory.Transcendence.Arith.Place
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c)) Real Real.instZero Real.instLE) x_1 x_3) (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) x_3) x) x_2))) (@Exists.intro (@OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) → Real) (fun (f : @OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) → Real) ↦ ∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c)), @Eq Real (f v) (Real.log (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.prime (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) v)))) (fun (x : @OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c)) ↦ Real.log (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.prime (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) x))) fun (x : @OAI.NumberTheory.Transcendence.Arith.Place (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c)) ↦ @rfl Real (Real.log (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.prime (@OAI.NumberTheory.EffectiveVojta.Fam.ty C N c) (ec_h0 c) (ec_h1 c) x))))))

variable {M N} [M.Basic] [M.NumberFieldTheory N] [M.Saturated]

omit [M.Basic] in
lemma sat {A : Fam C} (p : ℕ → M.ty A → Prop) (hp : ∀ i, M.Internal (p i))
    (h : ∀ n : ℕ, ∃ x, ∀ i < n, p i x) : ∃ x, ∀ i, p i x :=
  M.saturate p hp fun s => (h (s.sup id + 1)).imp fun _ hx i hi =>
    hx i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

end Build

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JetTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable (M)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def rules : Event (fun M : ManySortedModel C => Rules M) := by
  exact (ec85159_4372_1_520 C (ec85159_4372_1_561 C))

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_FinitePlaceCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full finite-place cost

Sum over the coordinates of absolute logs, at finite places only. Identify
the cost appearing in the transferred estimate in terms of the external tuple.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat]
variable {I : Type} [Fintype I]

/-- The full cost for tuple `y`. Subtract a big enough archimedean term and take
positive part to enforce zero at infinity. -/
def full (y : I → M.Q) : M.Cost .rat :=
  ((∑ i, |M.logAbs (y i)|) - M.arch .rat (∑ i, M.height (y i))) ⊔ 0

variable (y : I → M.Q) {v : M.Place .rat}

theorem full_inf (hv : v.IsInf) : full y v = 0 := by
  rw [full, Cost.sup_apply, Cost.zero_apply, Cost.sub_apply, arch_apply _ v, ite_eq_left hv,
    sup_eq_right, sub_nonpos]
  simp only [Cost.sum_apply, Cost.abs_apply]
  exact Finset.sum_le_sum fun _ _ => v.abs_logAbs_rat_le _

theorem full_fin (hv : ¬v.IsInf) : full y v = ∑ i, |M.logAbs (y i) v| := by
  rw [full, Cost.sup_apply, Cost.zero_apply, Cost.sub_apply, arch_apply _ v, ite_eq_right hv,
    sub_zero]
  simp only [Cost.sum_apply, Cost.abs_apply]
  exact sup_eq_left.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem full_nonneg : 0 ≤ full y := le_sup_right

class FullLaws (M : ManySortedModel C) [M.Basic] : Prop where
  inf (d : M.N) (y : Vec M) (v : M.Place .rat) : v.IsInf → cost d y v = 0
  zero (y : Vec M) (v : M.Place .rat) : ¬v.IsInf → cost 0 y v = 0
  succ (d : M.N) (y : Vec M) (v : M.Place .rat) :
    ¬v.IsInf → cost (d + 1) y v = cost d y v + |M.logAbs (y d) v|

variable [FullLaws M]

omit [M.NumberFieldTheory .rat] in
theorem cost_fin (hv : ¬v.IsInf) (d : ℕ) (x : Vec M) :
    cost d x v = ∑ i : Fin d, |M.logAbs (x i.val) v| := by
  induction d with
  | zero => rw [Nat.cast_zero, FullLaws.zero _ _ hv]; simp
  | succ d ih =>
    rw [Nat.cast_succ, FullLaws.succ _ _ _ hv, ih, Fin.sum_univ_castSucc]
    rfl

theorem cost_bundle [Packing M .rat] {d : ℕ} (e : I ≃ Fin d) (v : M.Place .rat) :
    cost d (bundle e y) v = full y v := by
  by_cases hv : v.IsInf
  · rw [FullLaws.inf _ _ _ hv, full_inf _ hv]
  rw [cost_fin hv, full_fin _ hv]
  refine (Fintype.sum_equiv e _ _ (fun i => ?_)).symm
  rw [← bundle_apply e y i]
  rfl

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_ParameterChoice
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.abs_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.fold_sup_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.nsmul_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.sum_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.sup'_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_inv _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_one _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_nsmul _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_sum _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selecting parameters

At scale `H`, points of height `O(H)`, jets of bounded degree and coefficients
of log size `o(H)`, we will use the transferred estimate. We allow the parameter
`n` to be as large as desired but standard-bounded. Then we can even use an
*unlimited* `c`, essentially by inverting `T` on unlimited arguments, so that

* the jets fit within the coefficient tolerance,
* the avoidance degree is standard-bounded, and
* the avoidances are only needed for log sizes `o(H)`.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u} (M : ManySortedModel C)

class TowerLaws : Prop where
  zero (x : M.R) : tower 0 x = x
  succ (k : M.N) (x : M.R) : tower (k + 1) x = M.exp (tower k x)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def towerLaws : ManySortedModel.Event (fun M : ManySortedModel C => TowerLaws M) := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) ↦ @HAdd.hAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c)
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@instHAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instAddNat) a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom
    (@OfNat.ofNat Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instOne)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000110000753001408) (instOfNatNat (nat_lit 1000110000753001408)))) fun (x : C) ↦ Real.exp) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) ↦ @HAdd.hAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@instHAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instAddNat) a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instOne)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000110000753001408) (instOfNatNat (nat_lit 1000110000753001408)))) fun (x : C) ↦ Real.exp) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))))))) fun (c : C) (k : Nat) (x : Real) ↦ @Function.iterate_succ_apply' Real Real.exp k x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMulZeroClass)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) ↦ @HAdd.hAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@instHAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instAddNat) a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instOne)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000110000753001408) (instOfNatNat (nat_lit 1000110000753001408)))) fun (x : C) ↦ Real.exp) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws C M)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMulZeroClass)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) fun (c : C) (x : Real) ↦ @Eq.refl Real (@Nat.iterate Real Real.exp (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMulZeroClass)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) ↦ @HAdd.hAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c)
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@instHAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instAddNat) a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom
    (@OfNat.ofNat Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instOne)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000110000753001408) (instOfNatNat (nat_lit 1000110000753001408)))) fun (x : C) ↦ Real.exp) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws C M)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMulZeroClass)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) M)
    (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) ↦ @HAdd.hAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c)
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@instHAdd (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instAddNat) a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000120000803001457) (instOfNatNat
    (nat_lit 1000120000803001457)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 1) (@One.toOfNat1 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instOne)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000110000753001408) (instOfNatNat (nat_lit 1000110000753001408)))) fun (x : C) ↦ Real.exp) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289)))) fun (x : C) (k : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) x) ↦ @Nat.iterate (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) x) Real.exp k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))))))) M) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws.mk C M ticket ticket_1)))

variable {M} [M.Basic] [TowerLaws M]
variable {H H' B L : M.R}

theorem tower_limited (k : ℕ) {x : M.R} (hx : Limited x) :
    Limited (tower k x) := by
  induction k with
  | zero => rwa [Nat.cast_zero, TowerLaws.zero]
  | succ k ih =>
    rw [Nat.cast_succ, TowerLaws.succ]
    exact ih.exp

theorem tower_inverse (k : ℕ) {y : M.R} (hy : Unlimited y) :
    ∃ x, Unlimited x ∧ tower k x = y := by
  induction k generalizing y with
  | zero => exact ⟨y, hy, by rw [Nat.cast_zero, TowerLaws.zero]⟩
  | succ k ih =>
    obtain ⟨x, hx, e⟩ := ih hy.log
    exact ⟨x, hx, by rw [Nat.cast_succ, TowerLaws.succ, e, M.exp_log hy.pos]⟩

/-- Minorization criterion based on our parameter choices.
`H'` is a height bound, `B` a lower threshold for `n`, `L` a jet log size. -/
theorem minor_of_parameters {x : M.R}
    (hH : Unlimited H) (hHH : H ≤ H') (hH' : Modest H H')
    (hB : Limited B) (hL : Little H L)
    (bound : ∀ (n c : M.R) (D : ℕ), 10 ≤ n → B ≤ n → 1 ≤ c →
      T M (n + c) ≤ H' → T M n ≤ D →
      L ≤ H' / T M (n + c) → Little H (H' / c) → x ≤ H' / n) :
    Minor H x := by
  intro k
  have ⟨m, hm⟩ := id hH'
  let n := max (max 10 B) ((k : M.R) * m)
  have n₁ : 10 ≤ n := (le_max_left _ B).trans (le_max_left ..)
  have hn : Limited n :=
    ((Limited.ofNat 10).max hB).max ((Limited.natCast k).mul (Limited.natCast m))

  have eqn : T M = tower ((10 ^ 2 : ℕ) : M.N) := by rw [Nat.cast_pow, Nat.cast_ofNat, T]
  have ⟨D, hD⟩ : Limited (T M n) := eqn ▸ tower_limited (10 ^ 2) hn

  let L' := max L 1
  have L₁ : 1 ≤ L' := le_max_right ..
  have hu : Unlimited (H' / L') := by
    intro t
    rw [lt_div_iff₀ (zero_lt_one.trans_le L₁)]
    exact ((hL.max (Limited.one.little hH)).minor.lt hH.pos t).trans_le hHH
  obtain ⟨z, hz, ez⟩ := tower_inverse (10 ^ 2) hu
  let c := z - n
  have hc : Unlimited c := fun t => lt_sub_iff_add_lt.mpr (hz.gt ((Limited.natCast t).add hn))
  have e : T M (n + c) = H' / L' := by rw [eqn, show n + c = z by dsimp [c]; abel, ez]

  have hx : x ≤ H' / n := by
    refine bound n c D n₁ ((le_max_right 10 B).trans (le_max_left ..)) hc.one_lt.le
      ?_ ((le_abs_self _).trans hD) ?_ ?_
    · rw [e]; exact div_le_self (hH.nonneg.trans hHH) L₁
    · rw [e, div_div_cancel₀ (hH.pos.trans_le hHH).ne']
      exact le_max_left ..
    · rw [div_eq_mul_inv]
      exact hH'.mul_tiny hc.tiny_inv hH.nonneg

  refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ ((by norm_num : (0 : M.R) < 10).trans_le n₁), mul_comm H]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (Nat.cast_nonneg k)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hH.nonneg

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_PrimeMarkers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Marking primes

As in `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes`, use a single auxiliary rational to mark
finite places where any of a finite number of tests fails. Here the
number of tests is external. Transfer a step adding one more test.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}

variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

/-- Existence of a rational marker for any finite family of tests,
of modest height provided all tests are of modest height. -/
def Markers (M : ManySortedModel C) [M.Basic] : Prop :=
  ∀ (H : M.R) {I : Type} [Finite I] (x : I → M.ty N), (∀ i, Modest H (M.height (x i))) →
  ∃ r : M.Q, Modest H (M.height (M.ratHom N r)) ∧
    ∀ (v : M.Place N), 0 < v.logP → ∀ i, M.logAbs (x i) v ≠ 0 →
      M.logAbs (M.ratHom N r) v = -v.logP

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_TransferOfAuxiliaries
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring the auxiliaries

Denominators, rounding and noise grid.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

class AuxiliaryLaws (M : ManySortedModel C) [M.Basic] : Prop where
  zero : Whole (0 : M.Q)
  one : Whole (1 : M.Q)
  mul {x y : M.Q} : Whole x → Whole y → Whole (x * y)
  den (x : M.Q) :
    ∃ r : M.Q, r ≠ 0 ∧ Whole r ∧ M.height r ≤ M.height x ∧ Whole (x * r) ∧
      ∀ v : M.Place .rat, ¬v.IsInf → M.logAbs r v = -max (M.logAbs x v) 0
  rounding (f : M.Cost .rat) :
    (∀ v, 0 ≤ f v) → ∀ (N : M.Z), 0 < N →
      ∃ r : M.Q, r ≠ 0 ∧ M.height r ≤ M.mean f ∧
        ∀ v : M.Place .rat, ¬v.IsInf →
          |M.logAbs r v| ≤ f v ∧ |M.logAbs r v| ≤ v.step + f v / M.ofInt N ∧
          ∀ y, |M.logAbs y v| ≤ f v → ∃ n : M.Z, -N ≤ n ∧ n ≤ N ∧
            |M.logAbs y v + M.ofInt n * M.logAbs r v| ≤ f v / M.ofInt N
  grid : ∃ v : M.Place .rat, ¬v.IsInf ∧ ∀ L : M.R, 0 ≤ L →
    ∃ r : M.Q, Whole r ∧ r ≠ 0 ∧ M.height r ≤ L ∧ |L + M.logAbs r v| ≤ 1

theorem ec12662_1503_1_100 :
    ∀ {x : Rat}, Iff (@IsIntegral.{0, 0} Int Rat Int.instCommRing (@CommRing.toRing.{0} Rat Rat.commRing) ec12662_1503_1_15 x) (@Exists.{1} Int fun (y : Int) ↦ @Eq.{1} Rat (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} Int Rat (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int (@CommRing.toCommSemiring.{0} Int Int.instCommRing))) (@Semiring.toNonAssocSemiring.{0} Rat (@CommSemiring.toSemiring.{0} Rat (@CommRing.toCommSemiring.{0} Rat Rat.commRing)))) Int (fun (x : Int) ↦ Rat) (@RingHom.instFunLike.{0, 0} Int Rat (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int (@CommRing.toCommSemiring.{0} Int Int.instCommRing))) (@Semiring.toNonAssocSemiring.{0} Rat (@CommSemiring.toSemiring.{0} Rat (@CommRing.toCommSemiring.{0} Rat Rat.commRing)))) (@Algebra.algebraMap.{0, 0} Int Rat (@CommRing.toCommSemiring.{0} Int Int.instCommRing) (@CommSemiring.toSemiring.{0} Rat (@CommRing.toCommSemiring.{0} Rat Rat.commRing)) ec12662_1503_1_15) y) x) :=
  @IsIntegrallyClosed.isIntegral_iff.{0, 0} Int Int.instCommRing Rat Rat.commRing ec12662_1503_1_15 Rat.isFractionRing (@IsDedekindRing.toIsIntegralClosure.{0} Int Int.instCommRing (@IsDedekindDomain.toIsDedekindRing.{0} Int Int.instCommRing (@IsPrincipalIdealRing.isDedekindDomain.{0} Int Int.instCommRing Int.instIsDomain (@EuclideanDomain.to_principal_ideal_domain.{0} Int Int.euclideanDomain))))

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end


