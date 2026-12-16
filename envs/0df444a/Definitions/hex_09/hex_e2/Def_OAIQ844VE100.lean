-- Prove2me | Definitions.hex_09.hex_e2.Def_OAIQ844VE100
-- name    : OAIQ844VE100
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:26:18.341355+00:00
-- url     : https://prove2.me/theorems/09e214d6-dc05-5cfd-818c-bc1f107fd869
-- title:
--   Definitions bundle OAIQ844VE100 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 34 declarations of OpenAI's Lean: 12 definitions, 2 inductive types or structures, 5 instances and 15 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ManySortedModel.exists_st`, `OAI.NumberTheory.EffectiveVojta.ModelInput`, `OAI.NumberTheory.EffectiveVojta.Patch.Transition`, `OAI.NumberTheory.EffectiveVojta.Routes.Exact`, `OAI.NumberTheory.EffectiveVojta.Routes.Lift`, `OAI.NumberTheory.EffectiveVojta.Routes.Valid`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Estimate`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.bundle`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.cost`, `OAI.NumberTheory.Transcendence.CDGA.family`, `OAI.NumberTheory.Transcendence.Effective.haltBy`, `OAI.NumberTheory.Vojta.Comparison.points`, `OAI.NumberTheory.Vojta.Comparison.schemePoint`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_ChartTransitions`, `EffectiveVojta_IntermediatePatches`, `EffectiveVojta_ManySortedModel_StandardElements`, `EffectiveVojta_ModelContactEncoding`, `EffectiveVojta_SolverTheorems`, `EffectiveVojta_Transfer_AuxiliaryIntegers`, `EffectiveVojta_Transfer_IntegerJetBound`, `EffectiveVojta_Transfer_JetTransfer`, `EffectiveVojta_Transfer_TupleEncoding`, `Transcendence_Arith_Place_Budget`, `Transcendence_Arith_Place_RelativeLemmas`, `Transcendence_Deep_CDGASh_Raw`, `Transcendence_Eff_Search`, `Transcendence_Geo_Log_Chart`, `Transcendence_Geo_Log_LogSch`, `Vojta_Comparison_Counting`, `Vojta_Geometry_ArithmeticJacobian_MarkedPrimes`, `Vojta_Geometry_Boundary_ChartBounds`, `Vojta_Geometry_Boundary_IntegralBound`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE043`, `OAIQ844VE044`, `OAIQ844VE045`, `OAIQ844VE047`, `OAIQ844VE053`, `OAIQ844VE054`, `OAIQ844VE055`, `OAIQ844VE057`, `OAIQ844VE065` and `OAIQ844VE072` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE123`, `OAIQ844VE140` and `OAIQ844VE141`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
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
import Mathlib.Algebra.Category.Grp.Injective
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
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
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
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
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
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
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
import Mathlib.Algebra.Order.Floor.Semiring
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
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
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
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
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
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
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
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Cardinality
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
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
import Mathlib.Data.Finsupp.Multiset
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
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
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
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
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
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.MinMax
import Mathlib.Order.WithBotTop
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Basic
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
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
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
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PrincipalIdealDomain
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
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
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
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ProxyType
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_b2.hex_e6.Def_OAIQ844VE043
import Definitions.hex_1b.hex_f5.Def_OAIQ844VE044
import Definitions.hex_47.hex_f2.Def_OAIQ844VE045
import Definitions.hex_e6.hex_56.Def_OAIQ844VE047
import Definitions.hex_46.hex_2c.Def_OAIQ844VE053
import Definitions.hex_7e.hex_c8.Def_OAIQ844VE054
import Definitions.hex_77.hex_d2.Def_OAIQ844VE055
import Definitions.hex_1c.hex_59.Def_OAIQ844VE057
import Definitions.hex_38.hex_24.Def_OAIQ844VE065
import Definitions.hex_13.hex_84.Def_OAIQ844VE072

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semidecision and search

* `semi` asks to compute a semidecision (r.e. predicate).
* `enumerate`: task of effectively enumerating a type.
* `can_semi_exists`: existential quantification over an enumerated type.
* `can_search`: find a witness for such an existential.
* `can_or_cases`, `can_decide_semi`: branching or deciding by parallel semidecision.

Manual tactics here (`eff_search`, `eff_search_eq`, `eff_or`,
`eff_true_semi`, `eff_false_semi`, `eff_semi_via`) supplement
those in Tactic.lean and Basic.lean.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Semidecidable = existential over a decidable predicate -/

open Nat.Partrec (Code)

/-- A bounded-time test. -/
def haltBy (i k : ℕ) : Prop :=
  ((Denumerable.ofNat Code i).evaln k 0).isSome


/-! ### Logic -/

/-! ### Dovetailing for natural numbers -/


/-! ### Parallel cases -/

/-! ### Effective enumeration -/


/-! ### Composing enumerations -/

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_IntermediatePatches
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinate recipes through intermediate patches

Primitive recursive composition combines local lift data on a source
patch with recipes on the target patches. It applies to height data on
a projective modification and to changes of patch on the same scheme.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

namespace Routes

-- Avoid expensive unification; Primcodable on large products
attribute [local irreducible] Primrec

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}

def Lift (f : Y ⟶ X) (a : Patch π) (α : K) (b : Patch ρ) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (y : Y.pt F), (f.pt y).support ∈ a.U →
    ∀ ys ∈ r.eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y)),
      y.support ∈ b.U ∧ ys = b.coord y

/-- Meaning: in each row the first recipe lifts to a certain patch when
it emits, the second is meaningful on that patch. Collectively the first
recipes always emit (on the source patch). -/
structure Valid (f : Y ⟶ X) (a : Patch π) (α : K) (L : Patch ρ → Recipe → Prop)
    (R : Routes) : Prop where
  row : ∀ p ∈ R, ∃ b, Lift f a α b p.1 ∧ L b p.2
  cover : ∀ {F : Type} [Field F] (y : Y.pt F), (f.pt y).support ∈ a.U →
    ∃ p ∈ R, (p.1.eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))).Nonempty

end Routes

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ChartTransitions
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transitions between coordinate patches

Graph equations give exact partial transitions on field points. Composing with these
transitions combines lifts on a cover into a single lift to a chosen patch. The proofs
use the methods of `HeightGraphEquations` and `ModelContactEncoding`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}

/-- Transition recipe: given coordinates in the first patch, emits precisely
the coordinates in the second patch (if the point is there). -/
def Patch.Transition (a b : Patch π) (α : K) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ a.U →
    ∀ ys : List F, ys ∈ r.eval ((π.pt x).toRingHom α) (a.coord x) ↔
      x.support ∈ b.U ∧ ys = b.coord x

namespace Routes

/-- Exact lift recipe: emits precisely the target coordinates, where applicable. -/
def Exact (f : Y ⟶ X) (a : Patch π) (α : K) (b : Patch ρ) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (y : Y.pt F), (f.pt y).support ∈ a.U →
    ∀ ys : List F, ys ∈ r.eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y)) ↔
      y.support ∈ b.U ∧ ys = b.coord y

end Routes

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_StandardElements
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Standard elements of a generic model

Every limited internal integer is standard. Every real number is the
standard part of a limited internal real number.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable (C : Type u)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Realizing the cut defined by each real number. -/
def exists_st : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] (r : ℝ), ∃ x : M.R, Limited x ∧ st x = r := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))))))))))))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] (r : Real), @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))))))))) fun (x : C) (a b : Real) ↦ @Exists.intro (Real → Prop) (fun (q : Real → Prop) ↦ ∀ (x : Real), Iff (q x) (And (@LE.le Real Real.instLE a x) (@LE.le Real Real.instLE x b))) (fun (x : Real) ↦ And (@LE.le Real Real.instLE a x) (@LE.le Real Real.instLE x b)) fun (x : Real) ↦ @Iff.rfl (And (@LE.le Real Real.instLE a x) (@LE.le Real Real.instLE x b)))
  (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated C M) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))))))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] (r : Real), @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (OAI.NumberTheory.EffectiveVojta.ManySortedModel.saturated C)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated C M) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))))))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] (r : Real), @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Saturated C M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil
    (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) c) Real.instLE a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))))))))))))) M) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] ↦
      have this := ticket;
      have internal := ticket_1;
      fun (r : Real) ↦
      let ι := @Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)));
      let mem := fun (i : ι) (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) x) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) x (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))));
      have fin := fun (s : Finset ι) ↦ @Or.casesOn (@Eq (Finset ι) s (@EmptyCollection.emptyCollection (Finset ι) (@Finset.instEmptyCollection ι))) (@Finset.Nonempty ι s) (fun (x : Or (@Eq (Finset ι) s (@EmptyCollection.emptyCollection (Finset ι) (@Finset.instEmptyCollection ι))) (@Finset.Nonempty ι s)) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ ∀ (i : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s i → mem i x) (@Finset.eq_empty_or_nonempty ι s) (fun (h : @Eq (Finset ι) s (@EmptyCollection.emptyCollection (Finset ι) (@Finset.instEmptyCollection ι))) ↦ @Eq.ndrec (Finset ι) (@EmptyCollection.emptyCollection (Finset ι) (@Finset.instEmptyCollection ι)) (fun (s : Finset ι) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ ∀ (i : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s i → mem i x) (@Exists.intro (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ ∀ (i : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) (@EmptyCollection.emptyCollection (Finset ι) (@Finset.instEmptyCollection ι)) i → mem i x) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@of_eq_true (∀ (a : @Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))), @Membership.mem (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@SetLike.instMembership (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Finset.instSetLike (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast
    (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) (@EmptyCollection.emptyCollection (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Finset.instEmptyCollection (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) a → And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) a))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) a))))) (@Eq.trans Prop (∀ (a : @Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))), @Membership.mem (@Subtype (Prod Rat Rat) fun
    (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@SetLike.instMembership (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Finset.instSetLike (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) (@EmptyCollection.emptyCollection (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Finset.instEmptyCollection (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And
    (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) a → And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) a))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M)
    (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) a))))) (∀ (a : @Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))), True) True (@forall_congr (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (fun (a : @Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) ↦ @Membership.mem
    (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@SetLike.instMembership (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Finset.instSetLike (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) (@EmptyCollection.emptyCollection (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Finset.instEmptyCollection (@Subtype (Prod Rat Rat) fun
    (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) a → And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) a))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M)
    (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) a))))) (fun (a : @Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) ↦ True) fun (i : @Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) ↦ @Eq.trans Prop (@Membership.mem (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))
    (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@SetLike.instMembership (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Finset.instSetLike (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) (@EmptyCollection.emptyCollection (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Finset.instEmptyCollection (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) i → And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))
    (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))))) (False → And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))))) True (@implies_congr (@Membership.mem (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast
    (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@SetLike.instMembership (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Finset.instSetLike (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) (@EmptyCollection.emptyCollection (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Finset.instEmptyCollection (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) i) False (And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M)
    (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))))) (And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun
    (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))))) (@eq_false (@Membership.mem (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r
    (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@SetLike.instMembership (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Finset.instSetLike (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) (@EmptyCollection.emptyCollection (Finset (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p))))) (@Finset.instEmptyCollection (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))) i) (@Finset.notMem_empty (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast
    (@Prod.snd Rat Rat p)))) i)) (@Eq.refl Prop (And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))))))) (@propext (∀ (a : False), (fun (a : False) ↦ And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M)
    (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))))) a) True (@IsEmpty.forall_iff False instIsEmptyFalse fun (a : False) ↦ And (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instZero))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M)
    (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))))))) (implies_true (@Subtype (Prod Rat Rat) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))))))) s (@Eq.symm (Finset ι) s (@EmptyCollection.emptyCollection (Finset ι) (@Finset.instEmptyCollection ι)) h)) fun (hs : @Finset.Nonempty ι s) ↦ @Exists.casesOn ι (fun (x : ι) ↦ And (@Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s x) (∀ (x' : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s x' → @LE.le Rat (@Preorder.toLE Rat (@PartialOrder.toPreorder Rat (@SemilatticeInf.toPartialOrder Rat (@Lattice.toSemilatticeInf Rat (@DistribLattice.toLattice Rat (@instDistribLatticeOfLinearOrder Rat Rat.linearOrder)))))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r)
    (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) x')) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) x)))) (fun (x : @Exists ι fun (x : ι) ↦ And (@Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s x) (∀ (x' : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s x' → @LE.le Rat (@Preorder.toLE Rat (@PartialOrder.toPreorder Rat (@SemilatticeInf.toPartialOrder Rat (@Lattice.toSemilatticeInf Rat (@DistribLattice.toLattice Rat (@instDistribLatticeOfLinearOrder Rat Rat.linearOrder)))))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) x')) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) x)))) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ ∀ (i : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership
    (Finset ι) ι (@Finset.instSetLike ι)) s i → mem i x) (@Finset.exists_max_image Rat ι Rat.linearOrder s (fun (i : ι) ↦ @Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)) hs) fun (t : ι) (h : And (@Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s t) (∀ (x' : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s x' → @LE.le Rat (@Preorder.toLE Rat (@PartialOrder.toPreorder Rat (@SemilatticeInf.toPartialOrder Rat (@Lattice.toSemilatticeInf Rat (@DistribLattice.toLattice Rat (@instDistribLatticeOfLinearOrder Rat Rat.linearOrder)))))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) x')) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)))) ↦ @And.casesOn (@Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s t) (∀ (x' : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership
    (Finset ι) ι (@Finset.instSetLike ι)) s x' → @LE.le Rat (@Preorder.toLE Rat (@PartialOrder.toPreorder Rat (@SemilatticeInf.toPartialOrder Rat (@Lattice.toSemilatticeInf Rat (@DistribLattice.toLattice Rat (@instDistribLatticeOfLinearOrder Rat Rat.linearOrder)))))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) x')) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))) (fun (x : And (@Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s t) (∀ (x' : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s x' → @LE.le Rat (@Preorder.toLE Rat (@PartialOrder.toPreorder Rat (@SemilatticeInf.toPartialOrder Rat (@Lattice.toSemilatticeInf Rat (@DistribLattice.toLattice Rat (@instDistribLatticeOfLinearOrder Rat Rat.linearOrder)))))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) x')) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat)
    (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)))) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ ∀ (i : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s i → mem i x) h fun (left : @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s t) (ht : ∀ (x' : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s x' → @LE.le Rat (@Preorder.toLE Rat (@PartialOrder.toPreorder Rat (@SemilatticeInf.toPartialOrder Rat (@Lattice.toSemilatticeInf Rat (@DistribLattice.toLattice Rat (@instDistribLatticeOfLinearOrder Rat Rat.linearOrder)))))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) x')) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))) ↦ @Exists.intro (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ ∀
    (i : ι), @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s i → mem i x) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))) fun (i : ι) (hi : @Membership.mem ι (Finset ι) (@SetLike.instMembership (Finset ι) ι (@Finset.instSetLike ι)) s i) ↦ @And.intro (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast
    (@Prod.snd Rat Rat p)))) i))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)))) (@Iff.mpr (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Preorder.toLE (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@PartialOrder.toPreorder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@SemilatticeInf.toPartialOrder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Lattice.toSemilatticeInf (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DistribLattice.toLattice (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@instDistribLatticeOfLinearOrder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst))))))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r)
    (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)))) (@LE.le Rat Rat.instLE (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))) (@Rat.cast_le (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And
    (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst)) (ht i hi)) (@Iff.mpr (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Preorder.toLE (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@PartialOrder.toPreorder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@SemilatticeInf.toPartialOrder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Lattice.toSemilatticeInf (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DistribLattice.toLattice (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@instDistribLatticeOfLinearOrder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst))))))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And
    (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)))) (@LE.le Rat Rat.instLE (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@Rat.cast_le (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))
    (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst)) (@Iff.mp (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)))) (@LE.le Rat Rat.instLE (@Prod.fst Rat Rat
    (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@Rat.cast_le (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)) Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing) (@LE.le.trans Real Real.instPreorder (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) (@Prod.snd Rat Rat
    (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@And.left (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)))) (@Subtype.property (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) t)) (@And.right (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat
    (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)))) (@Subtype.property (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)))));
      @Exists.casesOn (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) ↦ ∀ (i : ι), mem i x) (fun (x : @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) ↦ ∀ (i : ι), mem i x) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.saturate C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) M this ι (@Subtype.countable (Prod Rat Rat) (@instCountableProd Rat Rat (@Encodable.countable Rat Rat.instEncodable) (@Encodable.countable Rat Rat.instEncodable)) fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) mem (fun (i : ι) ↦ internal (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) i)))) fin) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (hx : ∀ (i : ι), mem i x) ↦
        @Exists.casesOn Rat (fun (q : Rat) ↦ @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r) (fun (x : @Exists Rat fun (q : Rat) ↦ @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (@exists_rat_lt Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing Real.instArchimedean r) fun (a : Rat) (ha : @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r) ↦
          @Exists.casesOn Rat (fun (q : Rat) ↦ @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (fun (x : @Exists Rat fun (q : Rat) ↦ @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (@exists_rat_gt Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing Real.instArchimedean r) fun (b : Rat) (hb : @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b)) ↦
            @And.casesOn (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat a b) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat a b))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat a b)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r ha) (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b) hb)))))) x) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) x (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat a b) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat a b))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat a b)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r ha) (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b) hb))))))) (fun (x : mem (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat a b) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat a b))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat a b)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r ha) (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b) hb))) x) ↦ @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (hx (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat a b) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat a b))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat a b)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r ha) (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b) hb)))) fun (hax : @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat a b) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat a b))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat a b)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r ha) (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b) hb)))))) x) (hxb : @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) x (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat a b) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat a b))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat a b)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r ha) (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b) hb))))))) ↦
              have h := @OAI.NumberTheory.EffectiveVojta.Limited.of_le_of_le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) a) x (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) b) (@OAI.NumberTheory.EffectiveVojta.Limited.ratCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) a) (@OAI.NumberTheory.EffectiveVojta.Limited.ratCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) b) hax hxb;
              @Exists.intro (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) x
                (@And.intro (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r) h
                  (@le_antisymm Real Real.partialOrder (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r
                    (@Decidable.byContradiction (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r) (Real.decidableLE (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r) fun (h_1 : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) ↦
                      @Exists.casesOn Rat (fun (q : Rat) ↦ And (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x))) (fun (x : @Exists Rat fun (q : Rat) ↦ And (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x))) ↦ False) (@exists_rat_btwn Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing Real.instArchimedean r (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq.mp (Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) r (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) (@propext (Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) r (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) (@not_le Real Real.linearOrder (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) h_1)) fun (q : Rat) (h_2 : And (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x))) ↦
                        @And.casesOn (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) (fun (x : And (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x))) ↦ False) h_2 fun (hq : @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (hq' : @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) ↦
                          have hxq := @And.right (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat a q) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat a q))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat a q)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r ha) (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) hq)))))) x) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) x (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat a q) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat a q))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat a q)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r ha) (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) hq))))))) (hx (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat a q) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat a q))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat a q)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) a) r ha) (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) hq))));
                          @LE.le.not_gt (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@PartialOrder.toPreorder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@SemilatticeInf.toPartialOrder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@Lattice.toSemilatticeInf (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@DistribLattice.toLattice (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@instDistribLatticeOfLinearOrder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst)))))) x (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) q) hxq (@OAI.NumberTheory.EffectiveVojta.Limited.lt (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) q) x (@OAI.NumberTheory.EffectiveVojta.Limited.ratCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) q) h (@Eq.mpr (@LT.lt Real Real.instLT (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) q)) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) (@LT.lt Real Real.instLT (@Rat.cast Real Real.instRatCast q) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) (@id (@Eq Prop (@LT.lt Real Real.instLT (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) q)) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) (@LT.lt Real Real.instLT (@Rat.cast Real Real.instRatCast q) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x))) (@congrArg Real Prop (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) q)) (@Rat.cast Real Real.instRatCast q) (fun (_a : Real) ↦ @LT.lt Real Real.instLT _a (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) (@OAI.NumberTheory.EffectiveVojta.st_ratCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) q))) hq')))
                    (@Decidable.byContradiction (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder)) r (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) (Real.decidableLE r (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x)) fun (h_1 : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder)) r (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x))) ↦
                      @Exists.casesOn Rat (fun (q : Rat) ↦ And (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r)) (fun (x : @Exists Rat fun (q : Rat) ↦ And (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r)) ↦ False) (@exists_rat_btwn Real Real.instField Real.linearOrder Real.instIsStrictOrderedRing Real.instArchimedean (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r (@Eq.mp (Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder)) r (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x))) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r) (@propext (Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) r (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x))) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r) (@not_le Real Real.linearOrder r (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x))) h_1)) fun (q : Rat) (h_2 : And (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r)) ↦
                        @And.casesOn (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r) (fun (x : And (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r)) ↦ False) h_2 fun (hq : @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q)) (hq' : @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r) ↦
                          have hqx := @And.left (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.fst Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat q b) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat q b))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat q b)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r hq') (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b) hb)))))) x) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLE) x (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) (@Prod.snd Rat Rat (@Subtype.val (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat q b) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat q b))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat q b)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r hq') (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b) hb))))))) (hx (@Subtype.mk (Prod Rat Rat) (fun (p : Prod Rat Rat) ↦ And (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat p)) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat p)))) (@Prod.mk Rat Rat q b) (@And.intro (@LE.le Real Real.instLE (@Rat.cast Real Real.instRatCast (@Prod.fst Rat Rat (@Prod.mk Rat Rat q b))) r) (@LE.le Real Real.instLE r (@Rat.cast Real Real.instRatCast (@Prod.snd Rat Rat (@Prod.mk Rat Rat q b)))) (@LT.lt.le Real Real.instPreorder (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) q) r hq') (@LT.lt.le Real Real.instPreorder r (@Rat.cast Real (@DivisionRing.toRatCast Real (@Field.toDivisionRing Real Real.instField)) b) hb))));
                          @LE.le.not_gt (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@PartialOrder.toPreorder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@SemilatticeInf.toPartialOrder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Lattice.toSemilatticeInf (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DistribLattice.toLattice (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@instDistribLatticeOfLinearOrder (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst)))))) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) q) x hqx (@OAI.NumberTheory.EffectiveVojta.Limited.lt (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) q) h (@OAI.NumberTheory.EffectiveVojta.Limited.ratCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) q) (@Eq.mpr (@LT.lt Real Real.instLT (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) q))) (@LT.lt Real Real.instLT (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Rat.cast Real Real.instRatCast q)) ((by (try delta OAI.NumberTheory.EffectiveVojta.ManySortedModel.R); exact (@congrArg Real Prop (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@Rat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@DivisionRing.toRatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst))) q)) (@Rat.cast Real Real.instRatCast q) (fun (_a : Real) ↦ @LT.lt Real Real.instLT (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) _a) (@OAI.NumberTheory.EffectiveVojta.st_ratCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) q)))) hq))))))))

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ModelContactEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding contact data from a model

The model input uses the same field element codes throughout, including
for coefficients in the ring of S-integers. It consists of

* A list of generators for the excluded primes, flattened to one list of field elements.
* An affine cover of the model with coordinates generating each patch ring over the S-integers.
* Graph equations for the identification of generic fibres. Coordinates on the source patch
  come first, followed by those on the model patch. Include patch equations where needed.
* Equations on each model patch for the support of the closed subscheme.

The conversion from `ModelInput` to `ContactCode` is primitive recursive.
-/

section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

/-- Model data: exclusion guards; list (for each chart): ((arity,
graph equations), target equations). -/
abbrev ModelInput := List Coeff × List ((ℕ × List Poly) × List Poly)

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

variable (v : Place K) {x : ι → K}

lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_LogSch
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log schemes

`LogSch` bundles a small scheme with a Zariski log structure, no further
hypotheses. We give the category, log pullback (`LogSch.pull`) and its
cartesian property, as well as trivial and divisorial examples.

`LogFam S` is the category of log schemes over S. `A.Map B u` are morphisms
over varying base, `DMap` for diagrams thereof.

Morphisms `f` have fields `f.hom`, `f.log`. Use `f.rawMap` on discontinuous
monoid sections and `f.hom.rawMap` on discontinuous ring sections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Filter Topology

namespace LogFam

variable {S T U : LogSch}

variable {A A' : LogFam S} {B B' : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

instance instFaithfulLogSchForget : (forget S).Faithful := ⟨fun e => hom_ext e⟩

section Diagram

end Diagram

end LogFam

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Chart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charts on log schemes

We use "chart" in a permissive sense: a morphism from a pre-log ring B
to global sections. In particular we reserve "strict chart" for when
this actually generates the log structure with no extra relations
(after logification).

`c : LogSch.Chart B S` has a classifying scheme morphism
`c.geom : S.X ⟶ Sp B.A`. We prove the universal property of
`LogSch.affine B`, or more generally any strict chart with
`c.geom` an isomorphism.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace PLRingSh

-- Low-priority fallbacks for unification of iterated field projections.
section
variable (S : LogSch)

@[reducible]
instance (priority := 10) instCommRingStalk (x : S.site.pt) : CommRing (S.PL.stalk x).A :=
  (S.PL.stalk x).ring

@[reducible]
instance (priority := 10) instCommMonoidStalk (x : S.site.pt) :
    CommMonoid (S.PL.stalk x).M :=
  (S.PL.stalk x).log.monoid
end

end PLRingSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGASh_Raw
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Products of CDGAs; raw elements

The product of stalks is a CDGA. Homogeneous elements which are also
global sections are exactly the terms of the global sections complex.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

namespace CDGA

variable {I : Type u}

/-- The pointwise product. -/
@[implicit_reducible]
def family (A : I → CDGA.{v}) : CDGA where
  carrier := (i : I) → A i
  deg j :=
    { carrier := {x | ∀ i, x i ∈ (A i).deg j}
      zero_mem' _ := zero_mem _
      add_mem' h k i := add_mem (h i) (k i)
      neg_mem' h i := neg_mem (h i) }
  sign :=
    { toFun x i := (A i).sign (x i)
      map_zero' := funext fun i => map_zero (A i).sign
      map_one' := funext fun i => map_one (A i).sign
      map_add' _ _ := funext fun i => map_add (A i).sign ..
      map_mul' _ _ := funext fun i => map_mul (A i).sign .. }
  sign_sign _ := funext fun i => (A i).sign_sign _
  one_mem i := (A i).one_mem
  mul_mem h k i := (A i).mul_mem (h i) (k i)
  sign_even he h := funext fun i => (A i).sign_even he (h i)
  sign_odd ho h := funext fun i => (A i).sign_odd ho (h i)
  comm_even he h _ := funext fun i => (A i).comm_even he (h i) _
  comm_odd ho h _ := funext fun i => (A i).comm_odd ho (h i) _
  mul_self_odd ho h := funext fun i => (A i).mul_self_odd ho (h i)
  d :=
    { toFun x i := (A i).d (x i)
      map_zero' := funext fun i => map_zero (A i).d
      map_add' _ _ := funext fun i => map_add (A i).d .. }
  d_mem h i := (A i).d_mem (h i)
  d_mul _ _ := funext fun i => (A i).d_mul ..
  d_sign _ := funext fun i => (A i).d_sign ..
  d_d _ := funext fun i => (A i).d_d ..

end CDGA

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_Counting
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passage for points and counting -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (AlgPoint ReductionModel)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k}
variable {F : Type} [Field F] [Algebra k F]

def points : Pt π F ≃ AlgPoint π F where
  toFun x := ⟨⟨x.val⟩, x.property⟩
  invFun x := ⟨x.val.hom, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev schemePoint (x : Pt π F) := (points x).val

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Boundary_ChartBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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


lemma hasMean_pos_logv (x : ℚ) :
    HasMean (fun v => max (logv v x) 0) (height x) := by
  have h := OAI.NumberTheory.ABC.hasMean_height_div x 1
  simp only [div_one, map_one] at h
  refine (congrArg (HasMean · (height x)) (funext fun v => ?_)).mp h
  unfold logv
  rcases le_total (v.abv x) 1 with hx | hx
  · rw [max_eq_right hx, Real.log_one,
      max_eq_right (Real.log_nonpos (v.abv.nonneg _) hx)]
  · rw [max_eq_left hx, max_eq_left (Real.log_nonneg hx)]

lemma hasMean_neg_logv (x : ℚ) :
    HasMean (fun v => max (-(logv v x)) 0) (height x) := by
  simpa only [logv, height_inv, map_inv₀, Real.log_inv] using hasMean_pos_logv x⁻¹

lemma logv_inf_nonneg (v : NumberField.InfinitePlace ℚ) {x : ℚ} (hx : IsIntegral ℤ x) :
    0 ≤ logv (.inf v) x := by
  obtain ⟨z, rfl⟩ := exists_int hx
  rw [logv_intCast]
  by_cases hz : z = 0
  · simp [hz]
  · apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs hz

/-! ## Realizing orders -/


/-- Realize finite-place targets. The input costs are nonnegative,
discrete at finite places. -/
lemma exists_prescribed {f : Place ℚ → ℝ} (hf : Light f) (hf0 : ∀ v, 0 ≤ f v)
    (hfq : ∀ v : FinPlace ℚ, ∃ n : ℤ, f (.fin v) = n * step v) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ mean f ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - f (.fin v) := by
  classical
  choose n hn using hfq
  have hf' := hf.hasFiniteSupport.comp_of_injective Place.fin_injective
  let t := hf'.toFinset
  let y (w : FinPlace ℚ) : ℚ := (w.resPrime.val : ℚ) ^ n w
  have hy w : y w ≠ 0 := zpow_ne_zero _ (prime_ne_zero w)
  let r := ∏ w ∈ t, y w
  have hr (v : FinPlace ℚ) : logv (.fin v) r = -f (.fin v) := by
    rw [logv_prod _ t hy, Finset.sum_eq_single v]
    · rw [logv_zpow, logv_prime, ite_eq_left rfl, mul_neg, hn]
    · intro w _ hne
      rw [logv_zpow, logv_prime, ite_eq_right hne, mul_zero]
    · intro h
      have h0 : f (.fin v) = 0 := by
        by_contra hn
        exact h (hf'.mem_toFinset.mpr hn)
      rw [logv_zpow, logv_prime, ite_eq_left rfl, mul_neg, ← hn, h0, neg_zero]

  have hi : IsIntegral ℤ r := (isIntegral_iff r).mpr fun v => by
    rw [hr, neg_nonpos]; exact hf0 _
  refine ⟨r, Finset.prod_ne_zero_iff.mpr (fun w _ => hy w), hi,
    (hasMean_neg_logv _).le hf.hasMean (fun v => max_le ?_ (hf0 v)), hr⟩
  cases v with
  | fin v => rw [hr, neg_neg]
  | inf v => exact (neg_nonpos.mpr (logv_inf_nonneg v hi)).trans (hf0 _)

/-- Choose a denominator with prescribed orders (the usual denominator up to sign). -/
lemma exists_den (x : ℚ) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ height x ∧ IsIntegral ℤ (x * r) ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - max (logv (.fin v) x) 0 := by
  rw [← (hasMean_pos_logv x).eq]
  obtain ⟨r, h0, hi, hh, he⟩ := exists_prescribed
    (hasMean_pos_logv x).light (fun v => le_max_right _ _) (by
      intro v
      rcases le_total (logv (.fin v) x) 0 with h | h
      · exact ⟨0, by rw [max_eq_right h, Int.cast_zero, zero_mul]⟩
      · exact ⟨-ord v x, by rw [max_eq_left h, logv_fin, Int.cast_neg, neg_mul]⟩)
  refine ⟨r, h0, hi, hh, ?_, he⟩
  by_cases hx : x = 0
  · rw [hx, zero_mul]; exact isIntegral_zero
  rw [isIntegral_iff]
  intro v
  rw [logv_mul _ hx h0, he, ← sub_eq_add_neg]
  exact sub_nonpos.mpr (le_max_left _ _)


/-! ## Costs -/

/-! ## Scaling and bounds -/

open Asymptotics


/-! ## Logarithmic Jacobians -/

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_RelativeLemmas
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic facts on places in extensions -/

section
noncomputable section


open NumberField Function Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

instance instSubsingletonAboveToRingHom (e : K ≃+* L) (v : Place K) : Subsingleton (Above e.toRingHom v) where
  allEq w z := Subtype.ext
    ((comap_symm_eq e w.property).symm.trans (comap_symm_eq e z.property))

instance instSubsingletonAboveId (v : Place K) : Subsingleton (Above (RingHom.id K) v) :=
  inferInstanceAs (Subsingleton (Above (RingEquiv.refl K).toRingHom v))

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_MarkedPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Marking primes

For any finite list of tests, mark all finite places where their
(nonzero) values might fail to be units. Marking is done by an
ordinary squarefree integer of bounded height, hence at marked
places it has valuation exactly one in rational steps.

This lemma is used to plant a variable-uniformizer function
in a limit field, so we can read the cost in the localized
determinant estimate at limit places.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Module

variable {K : Type} [Field K] [NumberField K]
variable {I : Type}

lemma exists_marker [Fintype I] (x : I → K) :
    ∃ r, 0 < r ∧ Marks r x ∧
      height (r : K) ≤ finrank ℚ K * (2 * ∑ i, height (x i)) := by
  let y := Sum.elim x (fun i => (x i)⁻¹)
  obtain ⟨D, hd, hd₁, hd₂⟩ := Place.exists_denominator y (Set.finite_range _)
  let r := ∏ p ∈ D.primeFactors, p
  have hr : 0 < r := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd D) hd
  refine ⟨r, hr, marks_of_denom hd hd₂, ?_⟩
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
  have hr₂ : (r : ℝ) ≤ D :=
    Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd D))
  rw [← Int.cast_natCast r, height_intCast, Int.norm_natCast, max_eq_right hr₁]
  refine ((Real.log_le_iff_le_exp (zero_lt_one.trans_le hr₁)).mpr (hr₂.trans hd₁)).trans ?_
  rw [← div_le_iff₀' (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K))),
    ← affineHeight_eq (Set.finite_range _)]
  refine (affineHeight_le_sum y).trans_eq ?_
  rw [Fintype.sum_sum_type, two_mul]
  simp only [y, Sum.elim_inl, Sum.elim_inr, height_inv]

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Boundary_IntegralBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The integral case

Given `IntegerJacobianBound`, prove the bound with full cost assuming the coordinates
are integers. This mainly involves moving between polynomial and field
representations. In particular, the polynomial Jacobians are equal to
the dlog Jacobians times the coordinate products times a common factor;
the common factor doesn't affect the argument, by product formula.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge
open MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Jacobian calculations -/


/-! ## Presenting the charts by polynomials -/

namespace Menu

variable {A S : Type}


/-! ## Applying the integer Jacobian bound -/

omit [DecidableEq I] in
lemma local_identity (v : Place ℚ) {z j r : ℚ} {y : I → ℚ} {t : I → ℤ}
    (ht : ∀ i, (t i : ℚ) = y i)
    (hz : z ≠ 0) (he : z = r * j * ∏ i, y i) :
    Real.log (v.abv z) - arch v (∑ i, Real.log |(t i : ℝ)|) =
    logv v r + (logv v j - full v y) := by
  rw [he, mul_ne_zero_iff] at hz
  obtain ⟨hr, hj⟩ := mul_ne_zero_iff.mp hz.1
  have hy i : y i ≠ 0 := Finset.prod_ne_zero_iff.mp hz.2 i (Finset.mem_univ i)
  rw [← logv, he, logv_mul _ hz.1 hz.2, logv_mul _ hr hj, logv_prod _ _ hy]
  cases v with
  | inf v =>
    simp_rw [← ht, logv_intCast]
    rw [full, arch_eq rfl, add_sub_cancel_right, sub_zero]
  | fin v =>
    have hn i : logv (.fin v) (y i) ≤ 0 := (isIntegral_iff _).mp
      (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, ht i⟩) v
    rw [arch_eq_zero (Place.not_isInf_fin v), sub_zero, full]
    simp only [abs_of_nonpos (hn _), Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc]


end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_IntegerJetBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Menu.local_identity

/-!
# A jet version of the effective integer Jacobian bound

We replace the integer polynomial parameters by their 1-jets and name
the avoidance condition using `Pair`. This is the estimate we will transfer.
It still deals with ordinary integer coordinates.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open Real MvPolynomial OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Jacobian (clearedJacobian)
open OAI.NumberTheory.Vojta.Geometry.Boundary

/-- Integer Jacobian estimate with jet data.

Base integer point `x`, directions `ξ`; chart integer coordinates `y`,
chart logarithmic directional derivatives `η`. `z`,`t` are the jet of a
common-denominator polynomial. The numerator polynomials must give the
jets predicted by the product rule. Provided the range and avoidance conditions,
the mean net gain (log absolute Jacobian determinant, minus untruncated charge)
on choosing one chart per place is at most `H/n`. -/
def Estimate (T : ℝ → ℝ) : Prop :=
  ∀ (d s : ℕ) (n c H : ℝ) (D : ℕ),
    0 < d → 0 < s → d ≤ n → s ≤ n →
    10 ≤ n → 1 ≤ c → 0 ≤ H → T (n + c) ≤ H → T n ≤ D →
  ∀ (x : ℕ → ℚ),
    (∀ y b, Pair d x y (H / c) (D + (D + 1) ^ d) 0 b → b = 0) →
    (∀ i < d, Whole (x i) ∧ height (x i) ≤ H) →
  ∀ (ξ : ℕ → ℕ → ℚ) (z : ℚ) (t : ℕ → ℚ),
    det d ξ ≠ 0 → z ≠ 0 →
    Jet d x ξ n (H / T (n + c)) z t →
  ∀ (y : ℕ → ℕ → ℚ) (η : ℕ → ℕ → ℕ → ℚ),
    (∀ a < s, det d (η a) ≠ 0) →
    (∀ a < s, ∀ i < d, Whole (y a i) ∧ y a i ≠ 0 ∧ height (y a i) ≤ H) →
    (∀ a < s, ∀ i < d, ∃ t',
      Jet d x ξ n (H / T (n + c)) (z * y a i) t' ∧
      ∀ j < d, t' j = z * (y a i * η a j i) + y a i * t j) →
  ∀ (f : RealWorld.Cost ℚ),
    (∀ v, ∃ a, a < s ∧ f v = RealWorld.logAbs (det d (η a)) v - cost d (y a) v) →
    RealWorld.mean f ≤ H / n

open OAI.NumberTheory.Transcendence.Arith.Gauge

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JetTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def cost (d : M.N) (y : Vec M) (v : M.Place .rat) : M.R :=
  M.fn (.nat ⟶ₛ vec ⟶ₛ Fam.rat.place ⟶ₛ .real)
    ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 284519015526232625500770911) (instOfNatNat (nat_lit 284519015526232625500770911))))) (fun _ => World.cost) d y v

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_TupleEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding finite tuples

Assuming `Packing` (which follows on the appropriate sorts from generic list
tools), we can pack external tuples as internal functions on the naturals
with the expected values at the corresponding indices. We show that square
arrays encoded like this have the expected determinant, using the alternating
property.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u} (M : ManySortedModel C)
variable {I : Type} {d : ℕ} (e : I ≃ Fin d) {A : Fam C}

class Packing (A : Fam C) : Prop where
  pack {I : Type} {d : ℕ} (e : I ≃ Fin d) (f : I → M.ty A) :
    ∃ g : M.ty (.nat ⟶ₛ A), ∀ i, g (idx M e i) = f i

section
variable {M} [Packing M A]

def bundle (f : I → M.ty A) : M.ty (.nat ⟶ₛ A) := (Packing.pack e f).choose

theorem bundle_apply (f : I → M.ty A) (i : I) :
    bundle e f (idx M e i) = f i :=
  (Packing.pack e f).choose_spec i

end

variable [M.Basic]

theorem idx_inj : Function.Injective (idx M e) := fun _ _ h =>
  e.injective (Fin.ext (Nat.cast_injective h))

theorem exists_idx {n : M.N} (h : n < d) : ∃ i, idx M e i = n := by
  obtain ⟨k, rfl⟩ := M.exists_natCast_of_le h.le
  refine ⟨e.symm ⟨k, Nat.cast_lt.mp h⟩, ?_⟩
  simp [idx]

theorem all_idx {P : M.N → Prop} (h : ∀ i, P (idx M e i)) :
    ∀ n < (d : M.N), P n := by
  intro n hn
  obtain ⟨i, rfl⟩ := exists_idx M e hn
  exact h i

open Function

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_AuxiliaryIntegers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Truncate.shift

/-!
# Integer auxiliaries over the rationals

Some standard estimates we'll transfer, in particular rounding in the value group
at primes.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open OAI.NumberTheory.Transcendence.Arith Real OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith.Gauge

theorem step_eq (v : FinPlace ℚ) : OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (.fin v) = step v := by
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  change OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v.place = _
  rw [OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_fin, he, Nat.cast_one, div_one]
  rfl

/-- Given mass `f` to truncate and integer `N > 0`: choose one integer `r` with prescribed
orders at all primes. At each prime, shifts by powers of `r` in [-N,N] reduce any log
bounded by `f` to size at most `f/N`. The finite log of `r` itself also costs at most
`f/N`, apart from one step. -/
theorem rounding (f : RealWorld.Cost ℚ) (hf : ∀ v, 0 ≤ f v) (N : ℤ) (hN : 0 < N) :
    ∃ r : ℚ, r ≠ 0 ∧ height r ≤ RealWorld.mean f ∧
      ∀ v : Place ℚ, ¬ v.IsInf →
        |logv v r| ≤ f v ∧ |logv v r| ≤ OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v + f v / N ∧
        ∀ y, |logv v y| ≤ f v → ∃ n : ℤ, -N ≤ n ∧ n ≤ N ∧
          |logv v y + n * logv v r| ≤ f v / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  let m (v : FinPlace ℚ) := ⌊f (.fin v) / step v⌋
  let k (v : FinPlace ℚ) := ⌈(m v : ℝ) / N⌉
  have hm v : 0 ≤ m v :=
    Int.floor_nonneg.mpr (div_nonneg (hf _) (step_pos v).le)
  have hm' v : m v * step v ≤ f (.fin v) :=
    (le_div_iff₀ (step_pos v)).mp (Int.floor_le _)
  let g (v : Place ℚ) : ℝ :=
    match v with
    | .inf _ => 0
    | .fin w => k w * step w
  have hg v : 0 ≤ g v := by
    cases v with
    | inf => exact le_rfl
    | fin v =>
      have hk : 0 ≤ k v :=
        Int.ceil_nonneg (div_nonneg (by exact_mod_cast hm v) (by positivity))
      exact mul_nonneg (by exact_mod_cast hk) (step_pos v).le
  have hg' v : g v ≤ f v := by
    cases v with
    | inf => exact hf _
    | fin v =>
      have hk : k v ≤ m v :=
        Int.ceil_le.mpr (div_le_self (by exact_mod_cast hm v) hN1)
      exact le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk : (k v : ℝ) ≤ m v) (step_pos v).le) (hm' v)
  have hfl : Light ⇑f := f.hasFiniteSupport
  have hgl : Light g := light_squeeze light_zero hfl hg hg'
  obtain ⟨r, hr, -, hh, he⟩ := exists_prescribed hgl hg (fun v => ⟨_, rfl⟩)
  refine ⟨r, hr, hh.trans (hgl.hasMean.le hfl.hasMean hg'), ?_⟩
  rintro (_ | v) hv
  · exact (hv rfl).elim
  rw [he, abs_neg, abs_of_nonneg (hg (.fin v)), step_eq]
  have hmn : (m v : ℝ) / N * step v ≤ f (.fin v) / N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hm' v) (by positivity)
  refine ⟨hg' (.fin v), ?_, ?_⟩
  · have hk : (k v : ℝ) ≤ (m v : ℝ) / N + 1 := (Int.ceil_lt_add_one _).le
    refine (mul_le_mul_of_nonneg_right hk (step_pos v).le).trans ?_
    rw [add_mul, one_mul, add_comm]
    gcongr
  · intro y hy
    have hy' : |ord v y| ≤ m v := by
      apply Int.le_floor.mpr
      rw [le_div_iff₀ (step_pos v), Int.cast_abs]
      rwa [logv_fin, abs_neg, abs_mul, abs_of_pos (step_pos v)] at hy
    obtain ⟨n, hn⟩ := Menu.Truncate.shift hN hy'
    refine ⟨n, n.property.1, n.property.2, ?_⟩
    change |logv _ y + n.val * -(k v * step v)| ≤ _
    rw [logv_fin, mul_neg, ← mul_assoc, ← neg_add, abs_neg, ← add_mul,
      abs_mul, abs_of_pos (step_pos v)]
    push_cast at hn
    exact (mul_le_mul_of_nonneg_right hn (step_pos v).le).trans hmn

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_SolverTheorems
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective Vojta solvers in standard projective coordinates

The library packages the standard opens and sections in an atlas. The
statements below use the fractions directly. We identify the two descriptions
and transport the encoding and the inequality to the original solvers.
-/

section
noncomputable section

open CategoryTheory

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace OAI.NumberTheory.EffectiveVojta.Solvers

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

attribute [instance] Problem.field Problem.nf

attribute [local instance] FieldOfDefinition.num

end OAI.NumberTheory.EffectiveVojta.Solvers

namespace AlgebraicGeometry.PSpace

variable {ι : Type}

theorem coordinateRatio_eq (i j : ι) :
    coordinateRatio i j = ⟨chart i, ratio i j⟩ :=
  (eq_of_heq (Sigma.mk.inj (chart_ratio_eq_proj i j)).2).symm

end AlgebraicGeometry.PSpace
end
end
end


