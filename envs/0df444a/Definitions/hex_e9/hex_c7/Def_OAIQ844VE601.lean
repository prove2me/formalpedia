-- Prove2me | Definitions.hex_e9.hex_c7.Def_OAIQ844VE601
-- name    : OAIQ844VE601
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T12:45:08.889682+00:00
-- url     : https://prove2.me/theorems/e9c7614b-0148-5203-8ffa-0f02a023123c
-- title:
--   Definitions bundle OAIQ844VE601 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 14 declarations of OpenAI's Lean: 13 definitions and 1 theorem. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Solvers.Contact.original`, `OAI.NumberTheory.EffectiveVojta.Solvers.Homogeneous.original`, `OAI.NumberTheory.EffectiveVojta.Solvers.Problem.original`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_774`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_775`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_776`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_777`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_778`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_779`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_780`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_781`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_782`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_783`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Main`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Main.lean), [`EffectiveVojta_SolverTheorems`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundle `OAIQ844VE600` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.prescribed_correct_s844` and `OAI.NumberTheory.EffectiveVojta.solve_correct_s844`.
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
import Definitions.hex_ba.hex_f8.Def_OAIQ844VE600

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective truncated Vojta inequality in bounded degree

The searches `solve` and `prescribe` use a single finite configuration.
`algorithms_correct` proves partial recursiveness and termination with the
specified output on every promised input. The last three theorems package
these witnesses and the geometric foundations of Theorem A.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel

-- Large instance trees for our nested data (query, answer).
set_option synthInstance.maxSize 1000

/-! ## Algorithms -/

/-! ## Verification -/

@[reducible] noncomputable def ec91817_1777_1_774 :
    Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 175758613032921094719031283903966372161724699542880833) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 141228908572732405559336941549833448120818821188243881) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 134587030274718104309699840218838589210159722783120481) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 124508049444602847288904317341693158101227184471872233) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 110910228785163897371537655638463049267444198991782745) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 108304096595594574935052278546780603828299972408710007) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_485 ec91817_1777_1_103 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.decodeD (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec91817_1777_1_433 ec91817_1777_1_83)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_213 ec91817_1777_1_139 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort x) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field x) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf x)))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 115723396185704236929395685642672048708530617848711729) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_342 ec91817_1777_1_134 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (l : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c)) (d : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (i : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @List.getD.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) l i d)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 124508049444602847288904317341693158101221184425872113) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_531 ec91817_1777_1_162 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c)
    (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ec91817_1777_1_29)))))) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_531 ec91817_1777_1_138 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ↦ @HDiv.hDiv.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@instHDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@DivInvMonoid.toDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@DivisionRing.toDivInvMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c)
    (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ec91817_1777_1_29)))) a b))))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 126206695335806207300144772099868718565045446797644841) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 124508049444602847288904317341693158101245184603872447) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_531 ec91817_1777_1_152 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c)
    (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ec91817_1777_1_29)))))) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 124508049444602847288904317341693158101257184675872535) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_531 ec91817_1777_1_132 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ↦ @HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@SubNegMonoid.toSub.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c)
    (@AddGroup.toSubNegMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ec91817_1777_1_29))))))) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_208 ec91817_1777_1_135 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @Inv.inv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@InvOneClass.toInv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c)
    (@DivInvOneMonoid.toInvOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@DivisionMonoid.toDivInvOneMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@DivisionCommMonoid.toDivisionMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@CommGroupWithZero.toDivisionCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@Semifield.toCommGroupWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instField))))))) a)))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 126206695335806207300144772099868718565055446839644847)
    (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_208 ec91817_1777_1_106 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @Neg.neg.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instNeg a)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 131805361329722709876037931511154244119354342284416675) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_348 ec91817_1777_1_128 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @List.getD.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) x))) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_406 ec91817_1777_1_154 fun
    (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mask (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort x) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field x) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf x))))))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 136400172168391307736228106549093105627086608638184367) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 136400172168391307736228106549093105627062608484184101) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 135511228295249456654737594481196142167555970638552041) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_356 ec91817_1777_1_114 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort x) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field x))) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (ec91817_1777_1_286 ec91817_1777_1_162 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Real.instAdd) a b))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 136400172168391307736228106549093105627068608530184221) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_286 ec91817_1777_1_138 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @HDiv.hDiv.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instHDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@DivInvMonoid.toDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Real.instDivInvMonoid)) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 136400172168391307736228106549093105627086608622184339) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_286 ec91817_1777_1_110 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World)
    (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @Max.max.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Real.instMax a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_286 ec91817_1777_1_124 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @Min.min.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Real.instMin a b))))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 137559188542721704997290170509450919808839485040903063) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 136400172168391307736228106549093105627086608662184435) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_286 ec91817_1777_1_152 fun
    (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Real.instMul) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 136400172168391307736228106549093105627098608734184523) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_286 ec91817_1777_1_132 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Real.instSub) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_328 ec91817_1777_1_108 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.logAbs (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) x) Rat.instField (@OAI.EcAux.ecaux_dd7d1baa40.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World x))))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (nat_lit 137559188542721704997290170589587003700679617070516441) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_527 ec91817_1777_1_108 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.logAbs (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 x) (ec91817_1777_1_255 x) (ec91817_1777_1_237 x))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 137559188542721704997290170672866354782198255529526359) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_267 ec91817_1777_1_108 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.logAbs (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort x) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field x) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf x))) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_553 ec91817_1777_1_135 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_465 c) ↦ @Inv.inv.{0}
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_465 c) (@InvOneClass.toInv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_465 c) (@DivInvOneMonoid.toInvOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_465 c) (@DivisionMonoid.toDivInvOneMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_465 c) (@Group.toDivisionMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_465 c) (@AlgEquiv.aut.{0, 0} Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) Rat.commSemiring (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (ec91817_1777_1_255 c)))) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c)
    (ec91817_1777_1_255 c)) (ec91817_1777_1_464 c))))))) a))))))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 160560367116934307779777843573630675856615593156006441) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 157462437769438248150602896332827069536398570226605321) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 143637346932499490751890419124341425579641480278842943) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 142953751338918032260897278385818712185592829253221755) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_545 ec91817_1777_1_159 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Rat.castHom.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (ec91817_1777_1_255 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 ec91817_1777_1_255 ec91817_1777_1_237 c)))
    (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_628 ec91817_1777_1_103 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.decodeD (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec91817_1777_1_634 ec91817_1777_1_146))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 150268300193538840456507314740594047628559726562183055) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_524 ec91817_1777_1_103 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.decodeD (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec91817_1777_1_474 ec91817_1777_1_201)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 155887404140881638178675655614633225744541553947009635) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_422 ec91817_1777_1_99 fun
    (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (k : Nat) ↦ @HPow.hPow.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@instHPow.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) Nat (@NPow.toPow.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@Monoid.toNPow.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@Semiring.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (ec91817_1777_1_255 c)))))))) a k)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (ec91817_1777_1_287 ec91817_1777_1_162 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instAdd) a b))))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 157462437769438248150602896332827069536422570380605587) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 157462437769438248150602896332827069536404570272605441) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (ec91817_1777_1_287 ec91817_1777_1_138 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @HDiv.hDiv.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instHDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instDiv) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 157462437769438248150602896332827069536422570364605559) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_287 ec91817_1777_1_110 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @Max.max.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@SemilatticeSup.toMax.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@Lattice.toSemilatticeSup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.linearOrder)))) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_287 ec91817_1777_1_124 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @Min.min.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@SemilatticeInf.toMin.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.linearOrder)))) a b)))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 157462437769438248150602896332827069536422570404605655) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_287 ec91817_1777_1_152 fun
    (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instMul) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 157462437769438248150602896332827069536434570476605743) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_287 ec91817_1777_1_132 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@SubNegMonoid.toSub.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@AddGroup.toSubNegMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c)
    (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instField))))))) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_459 ec91817_1777_1_135 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ↦ @Inv.inv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@InvOneClass.toInv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@DivInvOneMonoid.toInvOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@DivisionMonoid.toDivInvOneMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c)
    (@DivisionCommMonoid.toDivisionMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@CommGroupWithZero.toDivisionCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Semifield.toCommGroupWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ec91817_1777_1_29))))))) a)))))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 169880358582324953778054069335851198435337420711655745) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 160715934478377229414272249540749869412002073673146539) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 160560367116934307779777843573630675856625593198006447) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_459 ec91817_1777_1_106 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ↦ @Neg.neg.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c)
    (@NegZeroClass.toNeg.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@SubNegZeroMonoid.toNegZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@SubtractionMonoid.toSubNegZeroMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@SubtractionCommMonoid.toSubtractionMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@AddCommGroup.toDivisionAddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Ring.toAddCommGroup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) ec91817_1777_1_29)))))))) a)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 160715934478377229414272249540749869412002073673146509) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_297 ec91817_1777_1_122 fun
    (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Int.instLEInt a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_297 ec91817_1777_1_109 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Int.instLTInt a b)))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 161902118768378200885292668774717626046275892165916893) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_452 (OAI.NumberTheory.EffectiveVojta.Tag.atom
    (@OfNat.ofNat.{0} Nat (nat_lit 284518996526047624893770240) (instOfNatNat (nat_lit 284518996526047624893770240)))) fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 161902140392033203627214438174433831148425936379641659) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_377 (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 284519015526232625500770911) (instOfNatNat (nat_lit 284519015526232625500770911)))) fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.cost)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_450 ec91817_1777_1_162 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c)
    (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@Finsupp.instAdd.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instField) Real ec91817_1777_1_3)) a b))))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 169880358582324953778054069335851198435373420961656167) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 169880358582324953778054069335851198435361420849655983) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_450 ec91817_1777_1_110 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) ↦ @Max.max.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@SemilatticeSup.toMax.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@Finsupp.semilatticeSup.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instField) Real Real.instZero Real.instSemilatticeSup)) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 169880358582324953778054069335851198435361420865656011) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_450 ec91817_1777_1_124 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) ↦ @Min.min.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@SemilatticeInf.toMin.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@Finsupp.semilatticeInf.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instField) Real Real.instZero Real.instSemilatticeInf)) a b)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_450 ec91817_1777_1_132 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) ↦ @HSub.hSub.{0, 0, 0}
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) (@Finsupp.instSub.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Rat.instField) Real ec91817_1777_1_187)) a b)))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 172674453534035377571676705540608611264812277254587549) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_490 ec91817_1777_1_87 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @List.cons.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_217 x))) (@OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World
    (nat_lit 175758613032921094719031283823830288269884567513267455) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_328 ec91817_1777_1_143 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.hit (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) x) Rat.instField Rat.numberField)) (@OAI.NumberTheory.EffectiveVojta.Extraction.slot.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_527 ec91817_1777_1_143 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.hit (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 x) (ec91817_1777_1_255 x) (ec91817_1777_1_237 x))))))))) ec91817_1777_1_760

@[reducible] noncomputable def ec91817_1777_1_775 :
    Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_763 ec91817_1777_1_746

@[reducible] noncomputable def ec91817_1777_1_776 :
    (Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 479063483344482263819390941459528797834014843405610415) ec91817_1777_1_775

@[reducible] noncomputable def ec91817_1777_1_777 :
    Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_758 ec91817_1777_1_774

@[reducible] noncomputable def ec91817_1777_1_778 :
    (Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 280481237766610290323613855052404603232082724770249659) ec91817_1777_1_777

@[reducible] noncomputable def ec91817_1777_1_779 :
    Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_773 ec91817_1777_1_771

@[reducible] noncomputable def ec91817_1777_1_780 :
    (Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Extraction.join.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (nat_lit 1176304676371425250778370306) ec91817_1777_1_779

@[reducible] noncomputable def ec91817_1777_1_781 :
    Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_776 ec91817_1777_1_770

@[reducible] noncomputable def ec91817_1777_1_782 :
    Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_778 ec91817_1777_1_781

@[reducible] noncomputable def ec91817_1777_1_783 :
    Nat → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_780 ec91817_1777_1_782

/-! ## Results -/

end OAI.NumberTheory.EffectiveVojta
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

namespace OAI.NumberTheory.EffectiveVojta.Solvers

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

omit [NumberField K] [NumberField F] in
theorem coordinates_iff (e : ProjectiveEmbedding π) (x : X.pt F) (u : Fin e.n → F) :
    e.HasCoordinates x u ↔ e.Rep x u :=
  PSpace.hasCoordinates_iff _ _

def Homogeneous.original (c : Homogeneous π D) : HomogContact π D where
  S := c.S
  embedding := c.embedding
  equations := c.equations
  cuts := by
    refine ⟨c.cuts.1, ?_⟩
    intro L _ x u hu
    exact c.cuts.2 x u ((coordinates_iff _ _ _).mpr hu)

def Contact.original (t : Contact π D) : EffectiveVojta.Contact π D :=
  Sum.map id Homogeneous.original t

def Problem.original (P : Problem) : EffectiveVojta.Problem where
  K := P.K
  X := P.X
  π := P.π
  proper := P.proper
  smooth := P.smooth
  integral := P.integral
  D := P.D
  nc := P.nc
  err := P.err
  line := P.line
  big := P.big
  Y := P.Y
  f := P.f
  integralY := P.integralY
  projective := P.projective
  patches := P.patches
  iso_over := P.iso_over
  nonempty := P.nonempty
  hKD := P.hKD
  hA := P.hA
  contact := P.contact.original
  b := P.b
  ε := P.ε
  degree_pos := P.degree_pos
  eps_pos := P.eps_pos

-- The standard Primcodable instance on Input is large (nested products/lists).
set_option synthInstance.maxSize 1000

end OAI.NumberTheory.EffectiveVojta.Solvers
end
end
end


