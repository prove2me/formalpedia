-- Prove2me | Definitions.hex_a7.hex_3f.Def_OAIQ844VE598
-- name    : OAIQ844VE598
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T10:14:52.560489+00:00
-- url     : https://prove2.me/theorems/a73f3d1c-c45f-57e9-9e91-32b42282b3a9
-- title:
--   Definitions bundle OAIQ844VE598 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 664 declarations of OpenAI's Lean: 598 definitions and 66 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.config`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_0`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_1`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_101`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_102`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_103`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_104`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_105`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_106`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_107`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_108`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_109`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_11`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_110`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_111`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_112`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_113`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_114`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_115`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_116`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_117`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_118`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_119`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_12`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_120`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_121`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_122`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_123`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_124`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_125`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_126`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_128`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_129`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_130`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_132`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_133`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_134`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_135`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_136`, `OAI.NumberTheory.EffectiveVojta.ec91817_1777_1_137` and 558 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_IntegerBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/IntegerBound.lean), [`EffectiveVojta_Main`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Main.lean), [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean), [`EffectiveVojta_Obstruction_OneTarget`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/OneTarget.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE200`, `OAIQ844VE596` and `OAIQ844VE597` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE599`.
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
import Definitions.hex_ef.hex_a7.Def_OAIQ844VE200
import Definitions.hex_19.hex_cb.Def_OAIQ844VE596
import Definitions.hex_61.hex_57.Def_OAIQ844VE597

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

variable {P} (r : Plan P)

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

theorem ec53021_7088_1_894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Exists.{1} Nat fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 q)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 q)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) q → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 q e)) ec53021_7088_1_7 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @Exists.casesOn.{1} Nat (fun (j : Nat) ↦ @Eq.{1} Real (ec53021_7088_1_749 P r) (ec53021_7088_1_586 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) j)) (fun (x : @Exists.{1} Nat fun (j : Nat) ↦ @Eq.{1} Real (ec53021_7088_1_749 P r) (ec53021_7088_1_586 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) j)) ↦ @Exists.{1} Nat fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 q)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 q)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) q → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat
    (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 q e)) ec53021_7088_1_7) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub_grid P r) fun (j : Nat) (hj : @Eq.{1} Real (ec53021_7088_1_749 P r) (ec53021_7088_1_586 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) j)) ↦ @Exists.casesOn.{1} Nat (fun (j : Nat) ↦ @Eq.{1} Real (ec53021_7088_1_757 P r) (ec53021_7088_1_586 P (ec53021_7088_1_758 P r) j)) (fun (x : @Exists.{1} Nat fun (j : Nat) ↦ @Eq.{1} Real (ec53021_7088_1_757 P r) (ec53021_7088_1_586 P (ec53021_7088_1_758 P r) j)) ↦ @Exists.{1} Nat fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 q)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 q)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) q → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE
    (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j)
    (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 q e)) ec53021_7088_1_7) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.pad_grid P r) fun (k : Nat) (hk : @Eq.{1} Real (ec53021_7088_1_757 P r) (ec53021_7088_1_586 P (ec53021_7088_1_758 P r) k)) ↦ @Exists.casesOn.{1} Nat (fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) q → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 q e)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_771 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_763 P r) P_1 (ec53021_7088_1_643 P) (ec53021_7088_1_768 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 q) (ec53021_7088_1_771 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) D)) ec53021_7088_1_7) (fun (x : @Exists.{1} Nat fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) q → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 q e)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_765 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_763 P r) P_1 (ec53021_7088_1_643 P) (ec53021_7088_1_768 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 q)
    (ec53021_7088_1_765 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) D)) ec53021_7088_1_7) ↦ @Exists.{1} Nat fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 q)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 q)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) q → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin
    (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 q e)) ec53021_7088_1_7) (@ec53021_7088_1_748 P j (ec53021_7088_1_765 P r) hj) fun (e₁ : Nat) (first : @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀
    (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) q → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 q e₁)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_765 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_763 P r) P_1 (ec53021_7088_1_643 P) (ec53021_7088_1_768 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 q) (ec53021_7088_1_765 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) D)) ec53021_7088_1_7) ↦ @Exists.casesOn.{1} Nat (fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1
    (ec53021_7088_1_584 P) q → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 q e)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_774 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_780 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_773 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_780 P r)) P_1 (ec53021_7088_1_778 P r) (ec53021_7088_1_772 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 q) (ec53021_7088_1_780 P r)) (ec53021_7088_1_775 P r)) (ec53021_7088_1_776 P r) D)) ec53021_7088_1_7) (fun (x : @Exists.{1} Nat fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) q → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 q e)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)
    (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_774 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_777 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_773 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_777 P r)) P_1 (ec53021_7088_1_778 P r) (ec53021_7088_1_772 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 q) (ec53021_7088_1_777 P r)) (ec53021_7088_1_775 P r)) (ec53021_7088_1_776 P r) D)) ec53021_7088_1_7) ↦ @Exists.{1} Nat fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 q)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 q)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) q → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121
    (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun
    (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 q e)) ec53021_7088_1_7) (@ec53021_7088_1_642 P (ec53021_7088_1_774 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_lo P) (ec53021_7088_1_718 P) (ec53021_7088_1_740 P) (ec53021_7088_1_741 P) (ec53021_7088_1_746 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub_big P r) k (ec53021_7088_1_777 P r) hk) fun (e₂ : Nat) (outer : @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) q → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 q e₂)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_774 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)
    (ec53021_7088_1_777 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_773 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_777 P r)) P_1 (ec53021_7088_1_778 P r) (ec53021_7088_1_772 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 q) (ec53021_7088_1_777 P r)) (ec53021_7088_1_775 P r)) (ec53021_7088_1_776 P r) D)) ec53021_7088_1_7) ↦ @Exists.casesOn.{1} Nat (fun (e : Nat) ↦ ∀ (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Nonempty.{2} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CentralTransport P C (ec53021_7088_1_786 P r) e)) (fun (x : @Exists.{1} Nat fun (e : Nat) ↦ ∀ (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Nonempty.{2} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CentralTransport P C (ec53021_7088_1_786 P r) e)) ↦ @Exists.{1} Nat fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 q)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 q)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W
    (ec53021_7088_1_584 P) q → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))
    (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 q e)) ec53021_7088_1_7) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.middle P (ec53021_7088_1_786 P r) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.pad_lo P r) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.pad_le P r)) fun (e₃ : Nat) (med : ∀ (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Nonempty.{2} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CentralTransport P C (ec53021_7088_1_786 P r) e₃)) ↦ @Exists.intro.{1} Nat (fun (e : Nat) ↦ @Filter.Eventually.{0} Nat (fun (q : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 q)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE
    (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 q)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) q → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd
    (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 q e)) ec53021_7088_1_7) (ec53021_7088_1_798 e₁ e₂ e₃) (@ec53021_7088_1_56 (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) x → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 x e₂)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_794 P r))
    (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_799 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_796 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_799 P r)) P_1 (ec53021_7088_1_792 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 x) (ec53021_7088_1_799 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) D)) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 x)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 x)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) x → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net)
    (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 x (ec53021_7088_1_798 e₁ e₂ e₃))) outer (@ec53021_7088_1_56 (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) x → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 x e₁)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_800 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_796 P r) P_1 (ec53021_7088_1_643 P) (ec53021_7088_1_792 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 x) (ec53021_7088_1_800 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) D)) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys
    (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) x → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 x e₂)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_794 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_801 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_796 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_801 P r)) P_1 (ec53021_7088_1_792 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 x) (ec53021_7088_1_801 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) D)) x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE
    (ec53021_7088_1_631 P (ec53021_7088_1_9 x)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 x)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) x → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 x (ec53021_7088_1_798 e₁ e₂ e₃))) x) first (@ec53021_7088_1_56 (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @LE.le.{0} Real Real.instLE (ec53021_7088_1_590 P) (ec53021_7088_1_9 x)) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) x → @Exists.{1} Nat fun (D : Nat) ↦ And
    (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 x e₁)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_802 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_803 P r) P_1 (ec53021_7088_1_643 P) (ec53021_7088_1_805 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 x) (ec53021_7088_1_802 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) D)) x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) x → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 x e₂)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)
    (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_802 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_804 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_803 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_804 P r)) P_1 (ec53021_7088_1_805 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 x) (ec53021_7088_1_804 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) D)) x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 x)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 x)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) x → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp
    (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun
    (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 x (ec53021_7088_1_798 e₁ e₂ e₃))) x) x) (@Filter.Tendsto.eventually.{0, 0} Nat Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))))) ec53021_7088_1_7 (@Filter.atTop.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@LE.le.{0} Real Real.instLE (ec53021_7088_1_590 P)) (@tendsto_natCast_atTop_atTop.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instArchimedean) (@Filter.eventually_ge_atTop.{0} Real Real.instPreorder (ec53021_7088_1_590 P))) (@Filter.univ_mem'.{0} Nat ec53021_7088_1_7 (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @LE.le.{0} Real Real.instLE (ec53021_7088_1_590 P) (ec53021_7088_1_9 x)) x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0}
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) x → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 x e₁)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_806 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_807 P r) P_1 (ec53021_7088_1_643 P) (ec53021_7088_1_809 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 x) (ec53021_7088_1_806 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) D)) x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1
    (ec53021_7088_1_584 P) x → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 x e₂)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_806 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_808 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_807 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_808 P r)) P_1 (ec53021_7088_1_809 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 x) (ec53021_7088_1_808 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) D)) x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 x)) (ec53021_7088_1_9 T) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 x)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) x → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i))
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 x (ec53021_7088_1_798 e₁ e₂ e₃))) x) x) x) ((by (try delta Membership.mem Set Set.instMembership Set.ofPred); exact (fun (q : Nat) (hq : @LE.le.{0} Real Real.instLE (ec53021_7088_1_590 P) (ec53021_7088_1_9 q)) (h₁ : ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) q → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 q e₁)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P))
    (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_794 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_796 P r) P_1 (ec53021_7088_1_643 P) (ec53021_7088_1_792 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 q) (ec53021_7088_1_794 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) D)) (h₂ : ∀ (P_1 : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)), @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) P_1 (ec53021_7088_1_584 P) q → @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_201 q e₂)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_794 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_797 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_796 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_797 P r)) P_1 (ec53021_7088_1_792 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_95 (ec53021_7088_1_9 q) (ec53021_7088_1_797 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) D))
    (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int) (lo : @LE.le.{0} Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 q)) (ec53021_7088_1_9 T)) (hi : @LE.le.{0} Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 q))) (strong : @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) q) (target : ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) (helpers : ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le.{0} Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp
    (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (cong : ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd.{0} Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) ↦ @Nonempty.casesOn.{2} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CentralTransport P (ec53021_7088_1_824 P q hq T W lo hi strong) (ec53021_7088_1_817 P r) e₃) (fun (x : Nonempty.{2} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CentralTransport P (ec53021_7088_1_824 P q hq T W lo hi strong) (ec53021_7088_1_817 P r) e₃)) ↦ @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net))
    (ec53021_7088_1_821 e₁ e₂ e₃ q)) (med (ec53021_7088_1_824 P q hq T W lo hi strong)) fun (M : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CentralTransport P (ec53021_7088_1_824 P q hq T W lo hi strong) (ec53021_7088_1_817 P r) e₃) ↦ @Exists.casesOn.{1} Nat (fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_831 e₁ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_844 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_830 P r) W (ec53021_7088_1_643 P) (ec53021_7088_1_833 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_844 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) D)) (fun (x : @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_831 e₁ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_834 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_830 P r) W (ec53021_7088_1_643 P) (ec53021_7088_1_833 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_834 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) D)) ↦ @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_838 e₁ e₂ e₃ q)) (h₁ W strong) fun (m : Nat) (h : And (@LE.le.{0} Nat instLENat m (ec53021_7088_1_831 e₁ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_834 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_830 P r) W (ec53021_7088_1_643 P) (ec53021_7088_1_833 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_834 P r))
    (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) m)) ↦ @And.casesOn.{0} (@LE.le.{0} Nat instLENat m (ec53021_7088_1_848 e₁ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_850 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_849 P r) W (ec53021_7088_1_643 P) (ec53021_7088_1_845 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_850 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) m) (fun (x : And (@LE.le.{0} Nat instLENat m (ec53021_7088_1_848 e₁ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_850 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_849 P r) W (ec53021_7088_1_643 P) (ec53021_7088_1_845 P r) (ec53021_7088_1_95
    (ec53021_7088_1_815 q (ec53021_7088_1_850 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) m)) ↦ @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_854 e₁ e₂ e₃ q)) h fun (hm : @LE.le.{0} Nat instLENat m (ec53021_7088_1_848 e₁ q)) (fm : @OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_850 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_591 P) (ec53021_7088_1_849 P r) W (ec53021_7088_1_643 P) (ec53021_7088_1_845 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_850 P r)) (ec53021_7088_1_581 P)) (ec53021_7088_1_622 P) m) ↦ @Exists.casesOn.{1} Nat (fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_860 e₂ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)
    (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_850 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_869 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_849 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_869 P r)) W (ec53021_7088_1_845 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_869 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) D)) (fun (x : @Exists.{1} Nat fun (D : Nat) ↦ And (@LE.le.{0} Nat instLENat D (ec53021_7088_1_860 e₂ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_850 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_859 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_849 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_859 P r)) W (ec53021_7088_1_845 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_859 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) D)) ↦ @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat
    (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_862 e₁ e₂ e₃ q)) (h₂ W strong) fun (n : Nat) (h : And (@LE.le.{0} Nat instLENat n (ec53021_7088_1_860 e₂ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_850 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_859 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_849 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_859 P r)) W (ec53021_7088_1_845 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_859 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) n)) ↦ @And.casesOn.{0} (@LE.le.{0} Nat instLENat n (ec53021_7088_1_871 e₂ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_850 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_872 P r))
    (ec53021_7088_1_593 P) (ec53021_7088_1_849 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_872 P r)) W (ec53021_7088_1_845 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_872 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) n) (fun (x : And (@LE.le.{0} Nat instLENat n (ec53021_7088_1_871 e₂ q)) (@OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_850 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_872 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_849 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_872 P r)) W (ec53021_7088_1_845 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_872 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) n)) ↦ @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_874 e₁ e₂ e₃ q)) h fun (hn : @LE.le.{0} Nat instLENat n (ec53021_7088_1_871 e₂ q))
    (on : @OAI.NumberTheory.ABC.Transport.Shuttle (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_850 P r)) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_7088_1_872 P r)) (ec53021_7088_1_593 P) (ec53021_7088_1_849 P r) (@ec53021_7088_1_577 P (ec53021_7088_1_872 P r)) W (ec53021_7088_1_845 P r) (ec53021_7088_1_791 P r) (ec53021_7088_1_95 (ec53021_7088_1_815 q (ec53021_7088_1_872 P r)) (ec53021_7088_1_790 P r)) (ec53021_7088_1_793 P r) n) ↦ @Exists.casesOn.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P (ec53021_7088_1_887 P q hq T W lo hi strong) (ec53021_7088_1_886 P q hq T W lo hi strong) y) (fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P (ec53021_7088_1_887 P q hq T W lo hi strong) (ec53021_7088_1_886 P q hq T W lo hi strong) y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P (ec53021_7088_1_887 P q hq T W lo hi strong) (ec53021_7088_1_886 P q hq T W lo hi strong) y net) (ec53021_7088_1_888 P q hq T W y lo hi strong net)) (ec53021_7088_1_889 P e₃ q hq T W lo hi strong m n)) (fun (x : @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P (ec53021_7088_1_887 P q hq T W lo hi strong)
    (ec53021_7088_1_886 P q hq T W lo hi strong) y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P (ec53021_7088_1_887 P q hq T W lo hi strong) (ec53021_7088_1_886 P q hq T W lo hi strong) y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P (ec53021_7088_1_887 P q hq T W lo hi strong) (ec53021_7088_1_886 P q hq T W lo hi strong) y net) (ec53021_7088_1_888 P q hq T W y lo hi strong net)) (ec53021_7088_1_889 P e₃ q hq T W lo hi strong m n)) ↦ @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_885 e₁ e₂ e₃ q)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.realize P r (ec53021_7088_1_824 P q hq T W lo hi strong) e₃ M m n fm on y fun (j : Fin (ec53021_7088_1_576 P)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible.mk P (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ y i j) (target j) (fun (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (h : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ helpers i h j) fun (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (h : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ cong i h j) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P (ec53021_7088_1_887 P q hq T W lo hi strong) (ec53021_7088_1_886 P q hq T W lo hi strong) y) (size : @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P (ec53021_7088_1_887 P q hq T W lo hi strong) (ec53021_7088_1_886 P q hq T W lo hi strong) y net) (ec53021_7088_1_888 P q hq T W y lo hi strong net)) (ec53021_7088_1_889 P e₃ q hq T W lo hi strong m n)) ↦ @Eq.mpr.{0} (@Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_891 e₁ e₂ e₃ q)) (@Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat
    (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_892 e₁ e₂ e₃ q)) (@id.{0} (@Eq.{1} Prop (@Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_891 e₁ e₂ e₃ q)) (@Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_892 e₁ e₂ e₃ q))) (@ec53021_7088_1_19 (ec53021_7088_1_891 e₁ e₂ e₃ q) (ec53021_7088_1_892 e₁ e₂ e₃ q) (fun (_a : Nat) ↦ @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net)
    (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) _a) (ec53021_7088_1_819 q (ec53021_7088_1_813 e₁ e₂) e₃))) (@Eq.mpr.{0} (@Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_892 e₁ e₂ e₃ q)) (@Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_893 e₁ e₂ e₃ q)) (@id.{0} (@Eq.{1} Prop (@Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_892 e₁ e₂ e₃ q)) (@Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun
    (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_893 e₁ e₂ e₃ q))) (@ec53021_7088_1_19 (ec53021_7088_1_820 e₁ e₂ q) (ec53021_7088_1_890 e₁ e₂ q) (fun (_a : Nat) ↦ @Exists.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_211 _a (ec53021_7088_1_816 e₃ q))) (ec53021_7088_1_819 q e₁ e₂))) (@Exists.intro.{2} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) (fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le.{0} Nat instLENat (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_893 e₁ e₂ e₃ q)) net (@LE.le.trans.{0} Nat Nat.instPreorder (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P (ec53021_7088_1_887 P q hq T W lo hi strong)
    (ec53021_7088_1_886 P q hq T W lo hi strong) y net) (ec53021_7088_1_888 P q hq T W y lo hi strong net)) (ec53021_7088_1_889 P e₃ q hq T W lo hi strong m n) (ec53021_7088_1_893 e₁ e₂ e₃ q) size (@Nat.mul_le_mul_right (ec53021_7088_1_870 m n) (ec53021_7088_1_890 e₁ e₂ q) (ec53021_7088_1_880 P e₃ q hq T W lo hi strong) (@Nat.mul_le_mul m n (ec53021_7088_1_848 e₁ q) (ec53021_7088_1_871 e₂ q) hm hn))))))))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Transport at simulation primes. -/
theorem networks_exist : NetworksExist := by
  exact (fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Nonempty.casesOn (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (fun (x : Nonempty (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P)) ↦ @Exists Nat fun (e : Nat) ↦ @Filter.Eventually Nat (fun (q : Nat) ↦ ∀ (T : Nat) (W : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (y : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Fin (ec53021_7088_1_576 P) → Int), @LE.le Real Real.instLE (ec53021_7088_1_631 P (ec53021_7088_1_9 q)) (ec53021_7088_1_9 T) → @LE.le Real Real.instLE (ec53021_7088_1_9 T) (ec53021_7088_1_637 P (ec53021_7088_1_9 q)) → @OAI.NumberTheory.ABC.Decoder.PacketSys.Strong (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) W (ec53021_7088_1_584 P) q → (∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j))) (Real.exp (ec53021_7088_1_121 (ec53021_7088_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @LE.le Real Real.instLE (ec53021_7088_1_27 (ec53021_7088_1_23 (y i j))) (Real.exp (ec53021_7088_1_95 (Real.exp (ec53021_7088_1_252 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) → (∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (j : Fin (ec53021_7088_1_576 P)), @Dvd.dvd Int Int.instDvd (ec53021_7088_1_200 (ec53021_7088_1_21 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec53021_7088_1_87 (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) j) (y i j))) → @Exists (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) fun (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W y) ↦ @LE.le Nat instLENat (@Fintype.card (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.D P T W y net) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network.fin P T W y net)) (ec53021_7088_1_201 q e)) ec53021_7088_1_7) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.plan P) (ec53021_7088_1_894 P))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_OneTarget
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-target obstruction

The transport networks imply the probe obstruction by a cost bound.
A pair of agreeing jets with the stated degree gain would produce
certified probes, contradicting that obstruction.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

/-- Agreement of Witt jets with the stated degree gain is impossible. -/
theorem no_jet_agreement : NoJetAgreement :=
  no_jet_agreement_of_probe_obstruction
    (probe_obstruction_of_networks PrimeTransport.networks_exist)

end OAI.NumberTheory.EffectiveVojta.Obstruction
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_IntegerBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective integer Jacobian bound

A violation of the bound produces a gluing seed at a single target.
The resulting jet agreement contradicts the arithmetic obstruction.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

/-- The integer Jacobian estimate with exponential tower height 100. -/
theorem integer_jacobian_bound : IntegerJacobianBound :=
  Charts.bound_of_noSeed (noSeed_of_noJetAgreement Obstruction.no_jet_agreement)

end OAI.NumberTheory.EffectiveVojta.Jacobian
end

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

noncomputable def req : Request Algorithm.Promise Algorithm.Reject :=
  Algorithm.request (Transfer.transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound)

/-! ## Algorithms -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Closed search configuration expanded to a tree of constructors and natural literals. -/
noncomputable def config : Config := (req.cfg)

/-- Algorithm for constant-finding mode (run steps 0,1,..., stop at first output). -/
@[expose] noncomputable def solve : Input →. Cut × ℤ :=
  Algorithm.solve config.step

/-- Algorithm for prescribed-constant mode. -/
@[expose] noncomputable def prescribe : Input × ℤ →. Cut :=
  Algorithm.prescribe config.step

/-! ## Verification -/

@[reducible] noncomputable def ec91817_1777_1_0 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.HeightCode → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.HeightCode → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode

@[reducible] noncomputable def ec91817_1777_1_1 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  @OAI.NumberTheory.EffectiveVojta.Fam.tag.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible] noncomputable def ec91817_1777_1_2 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat

@[reducible] noncomputable def ec91817_1777_1_3 :
    AddZeroClass.{0} Real :=
  @AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid

theorem ec91817_1777_1_4 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

@[reducible] noncomputable def ec91817_1777_1_5 :
    {β : Type} → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) → OAI.NumberTheory.EffectiveVojta.Named β → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) β) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff)

@[reducible] noncomputable def ec91817_1777_1_6 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Poly

@[reducible] noncomputable def ec91817_1777_1_7 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

theorem ec91817_1777_1_8 :
    Nonempty.{1} Bool :=
  @instNonemptyOfInhabited.{1} Bool instInhabitedBool

@[reducible] noncomputable def ec91817_1777_1_9 :
    Primcodable.{0} Nat :=
  @Primcodable.ofDenumerable.{0} Nat Denumerable.nat

theorem ec91817_1777_1_10 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.EqPatch → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Packet → Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet

@[reducible] noncomputable def ec91817_1777_1_11 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Coeff

@[reducible] noncomputable def ec91817_1777_1_12 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.ContactCode → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.ContactCode → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.ContactCode

theorem ec91817_1777_1_13 :
    ∀ {β : Type}, Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} β → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec91817_1777_1_14 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.EqPatch → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.EqPatch → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.EqPatch

@[reducible] noncomputable def ec91817_1777_1_15 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.Params → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Algorithm.Params → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.Params

@[reducible] noncomputable def ec91817_1777_1_16 :
    {β : Type} → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named β → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec91817_1777_1_17 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

theorem ec91817_1777_1_18 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))) :=
  @OAI.EcAux.ecaux_7a5ff41da0 OAI.NumberTheory.EffectiveVojta.Packet (show Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) from inferInstance)

theorem ec91817_1777_1_19 :
    Nonempty.{1} Int :=
  @instNonemptyOfInhabited.{1} Int Int.instInhabited

@[reducible] noncomputable def ec91817_1777_1_20 :
    {β : Type} → Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) → Primcodable.{0} β → Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) β) :=
  @Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff)

@[reducible] noncomputable def ec91817_1777_1_21 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible] noncomputable def ec91817_1777_1_22 :
    {β : Type} → Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Primcodable.{0} β → Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

theorem ec91817_1777_1_23 :
    ∀ {β : Type}, Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) → Nonempty.{1} β → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) β) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff)

theorem ec91817_1777_1_24 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet) :=
  @OAI.EcAux.ecaux_04ffc7dea7 OAI.NumberTheory.EffectiveVojta.Packet (show Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_25 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Packet → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Packet → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet

@[reducible] noncomputable def ec91817_1777_1_26 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Recipe

theorem ec91817_1777_1_27 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Recipe → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Recipe → Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe

theorem ec91817_1777_1_28 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.HeightCode → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.ContactCode → Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode

@[reducible] noncomputable def ec91817_1777_1_29 :
    Field.{0} (@AlgebraicClosure.{0} Rat Rat.instField) :=
  @AlgebraicClosure.instField.{0} Rat Rat.instField

theorem ec91817_1777_1_30 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet)) :=
  @OAI.EcAux.ecaux_5bea9782a5 OAI.NumberTheory.EffectiveVojta.Packet (show Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_31 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.RatCode → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.RatCode → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.RatCode

@[reducible] noncomputable def ec91817_1777_1_32 :
    Primcodable.{0} Int :=
  @Primcodable.ofDenumerable.{0} Int Denumerable.int

@[reducible] noncomputable def ec91817_1777_1_33 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

@[reducible] noncomputable def ec91817_1777_1_34 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_35 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_36 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  @OAI.NumberTheory.EffectiveVojta.Fam.tag.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_37 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_38 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Clause → Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Clause List.instMonad.{0}

@[reducible] noncomputable def ec91817_1777_1_39 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_40 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Poly → Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0}

@[reducible] noncomputable def ec91817_1777_1_41 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_42 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_43 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Coeff → Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Coeff List.instMonad.{0}

@[reducible] noncomputable def ec91817_1777_1_44 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_45 :
    Nonempty.{1} (List.{0} Nat) → OAI.NumberTheory.EffectiveVojta.Named (List.{0} Nat) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} Nat)

@[reducible] noncomputable def ec91817_1777_1_46 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_47 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_48 :
    Nonempty.{1} (List.{0} Nat) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Coeff → Nonempty.{1} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff

@[reducible] noncomputable def ec91817_1777_1_49 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

theorem ec91817_1777_1_50 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.RatCode → Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0}

@[reducible] noncomputable def ec91817_1777_1_51 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_52 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_53 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)

@[reducible] noncomputable def ec91817_1777_1_54 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff)

@[reducible] noncomputable def ec91817_1777_1_55 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec91817_1777_1_56 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_57 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Recipe → Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec91817_1777_1_58 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_59 :
    Real → Real :=
  @abs.{0} Real Real.lattice Real.instAddGroup

theorem ec91817_1777_1_60 :
    Nonempty.{1} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.Mode → Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) :=
  @instNonemptyProd.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode

theorem ec91817_1777_1_61 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.HeightCode → Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) → Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)

theorem ec91817_1777_1_62 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) :=
  ec91817_1777_1_28 (show Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) from inferInstance) (show Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))))) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_63 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat Int) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat Int OAI.NumberTheory.EffectiveVojta.instNamedNat OAI.NumberTheory.EffectiveVojta.instNamedInt

@[reducible] noncomputable def ec91817_1777_1_64 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.place.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf

theorem ec91817_1777_1_65 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece List.instMonad.{0} OAI.EcAux.ecaux_c9100753df

@[reducible] noncomputable def ec91817_1777_1_66 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

theorem ec91817_1777_1_67 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  ec91817_1777_1_38 (show Nonempty.{1} (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_69 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)

@[reducible] noncomputable def ec91817_1777_1_70 :
    Primcodable.{0} (List.{0} Nat) :=
  @Primcodable.list.{0} Nat ec91817_1777_1_9

@[reducible] noncomputable def ec91817_1777_1_71 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet) → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet)

@[reducible] noncomputable def ec91817_1777_1_72 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf

@[reducible] noncomputable def ec91817_1777_1_73 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible] noncomputable def ec91817_1777_1_74 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible] noncomputable def ec91817_1777_1_75 :
    @OAI.NumberTheory.EffectiveVojta.Transfer.Extension.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf :=
  @OAI.NumberTheory.EffectiveVojta.Transfer.Extension.chosen.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf

theorem ec91817_1777_1_76 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec91817_1777_1_13 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

theorem ec91817_1777_1_77 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  ec91817_1777_1_50 OAI.EcAux.ecaux_1e92425526

@[reducible] noncomputable def ec91817_1777_1_78 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Int Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat

@[reducible] noncomputable def ec91817_1777_1_79 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_80 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  ec91817_1777_1_43 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_81 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_21 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_21

@[reducible] noncomputable def ec91817_1777_1_82 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_21

theorem ec91817_1777_1_83 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  ec91817_1777_1_40 OAI.EcAux.ecaux_60c75b223a

@[reducible] noncomputable def ec91817_1777_1_84 :
    Nonempty.{1} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec91817_1777_1_85 :
    Nonempty.{1} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode)

theorem ec91817_1777_1_86 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) :=
  ec91817_1777_1_27 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) from inferInstance) (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_87 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))

@[reducible] noncomputable def ec91817_1777_1_88 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_89 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_90 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775231832725435189261511) (instOfNatNat (nat_lit 161775231832725435189261511)))

@[reducible] noncomputable def ec91817_1777_1_91 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_58 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_92 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)

@[reducible] noncomputable def ec91817_1777_1_93 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_94 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 184121298420746285496273533) (instOfNatNat (nat_lit 184121298420746285496273533)))

@[reducible] noncomputable def ec91817_1777_1_95 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_96 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet) → Nonempty.{1} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet)) :=
  @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet) List.instMonad.{0}

@[reducible] noncomputable def ec91817_1777_1_97 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))

@[reducible] noncomputable def ec91817_1777_1_98 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))

@[reducible] noncomputable def ec91817_1777_1_99 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000121000810001487) (instOfNatNat (nat_lit 1000121000810001487)))

theorem ec91817_1777_1_100 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Coeff → Nonempty.{1} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet)) → Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))

@[reducible] noncomputable def ec91817_1777_1_101 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 282236832629652829872846874) (instOfNatNat (nat_lit 282236832629652829872846874)))

@[reducible] noncomputable def ec91817_1777_1_102 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_42 (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_103 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 148945656626621017657399521) (instOfNatNat (nat_lit 148945656626621017657399521)))

@[reducible] noncomputable def ec91817_1777_1_104 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_58 (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_105 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 549505719688879257985871079) (instOfNatNat (nat_lit 549505719688879257985871079)))

@[reducible] noncomputable def ec91817_1777_1_106 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000119000788001423) (instOfNatNat (nat_lit 1000119000788001423)))

@[reducible] noncomputable def ec91817_1777_1_107 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062683034652203826) (instOfNatNat (nat_lit 489419801062683034652203826)))

@[reducible] noncomputable def ec91817_1777_1_108 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 262258640031860251577660148) (instOfNatNat (nat_lit 262258640031860251577660148)))

@[reducible] noncomputable def ec91817_1777_1_109 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000449) (instOfNatNat (nat_lit 1000114000449)))

@[reducible] noncomputable def ec91817_1777_1_110 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000778001419) (instOfNatNat (nat_lit 1000118000778001419)))

@[reducible] noncomputable def ec91817_1777_1_111 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_112 :
    (L : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World L c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instField) L inst → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.hom.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instField

@[reducible] noncomputable def ec91817_1777_1_113 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_114 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 15515150595834768732484380) (instOfNatNat (nat_lit 15515150595834768732484380)))

@[reducible] noncomputable def ec91817_1777_1_115 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775213832568434715261012) (instOfNatNat (nat_lit 161775213832568434715261012)))

@[reducible] noncomputable def ec91817_1777_1_116 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_82 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort

@[reducible] noncomputable def ec91817_1777_1_117 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 450130564837341039221557043) (instOfNatNat (nat_lit 450130564837341039221557043)))

@[reducible] noncomputable def ec91817_1777_1_118 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775228832706435147261475) (instOfNatNat (nat_lit 161775228832706435147261475)))

@[reducible] noncomputable def ec91817_1777_1_119 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_120 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 477884592153706474581329317) (instOfNatNat (nat_lit 477884592153706474581329317)))

@[reducible] noncomputable def ec91817_1777_1_121 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))

@[reducible] noncomputable def ec91817_1777_1_122 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))

@[reducible] noncomputable def ec91817_1777_1_123 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_34

@[reducible] noncomputable def ec91817_1777_1_124 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000786001433) (instOfNatNat (nat_lit 1000118000786001433)))

@[reducible] noncomputable def ec91817_1777_1_125 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 296444440859440769981256269) (instOfNatNat (nat_lit 296444440859440769981256269)))

@[reducible] noncomputable def ec91817_1777_1_126 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_127 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Poly → Nonempty.{1} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyProd.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly ec91817_1777_1_4

@[reducible] noncomputable def ec91817_1777_1_128 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 21077735802703085843396781) (instOfNatNat (nat_lit 21077735802703085843396781)))

@[reducible] noncomputable def ec91817_1777_1_129 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_130 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_56

theorem ec91817_1777_1_131 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  ec91817_1777_1_48 OAI.EcAux.ecaux_1a318cdc03 OAI.EcAux.ecaux_86d2d9798c

@[reducible] noncomputable def ec91817_1777_1_132 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000124000834001511) (instOfNatNat (nat_lit 1000124000834001511)))

@[reducible] noncomputable def ec91817_1777_1_133 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775217832608434845261154) (instOfNatNat (nat_lit 161775217832608434845261154)))

@[reducible] noncomputable def ec91817_1777_1_134 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 141743180769358085119245808) (instOfNatNat (nat_lit 141743180769358085119245808)))

@[reducible] noncomputable def ec91817_1777_1_135 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000767001420) (instOfNatNat (nat_lit 1000114000767001420)))

@[reducible] noncomputable def ec91817_1777_1_136 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))

@[reducible] noncomputable def ec91817_1777_1_137 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_138 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000109000732001360) (instOfNatNat (nat_lit 1000109000732001360)))

@[reducible] noncomputable def ec91817_1777_1_139 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775231832732435215261530) (instOfNatNat (nat_lit 161775231832732435215261530)))

@[reducible] noncomputable def ec91817_1777_1_140 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_141 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_142 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 595495112736654585685582174) (instOfNatNat (nat_lit 595495112736654585685582174)))

@[reducible] noncomputable def ec91817_1777_1_143 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 296444440859430769929256210) (instOfNatNat (nat_lit 296444440859430769929256210)))

@[reducible] noncomputable def ec91817_1777_1_144 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062692034693203868) (instOfNatNat (nat_lit 489419801062692034693203868)))

@[reducible] noncomputable def ec91817_1777_1_145 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))

theorem ec91817_1777_1_146 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  ec91817_1777_1_57 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) from inferInstance) (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_147 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 432884070151403469990325823) (instOfNatNat (nat_lit 432884070151403469990325823)))

@[reducible] noncomputable def ec91817_1777_1_148 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_149 :
    Nonempty.{1} OAI.NumberTheory.EffectiveVojta.RatCode → Nonempty.{1} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyProd.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode ec91817_1777_1_4

@[reducible] noncomputable def ec91817_1777_1_150 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 374487141145467296753783854) (instOfNatNat (nat_lit 374487141145467296753783854)))

@[reducible] noncomputable def ec91817_1777_1_151 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 143102769718304341311220775) (instOfNatNat (nat_lit 143102769718304341311220775)))

@[reducible] noncomputable def ec91817_1777_1_152 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))

@[reducible] noncomputable def ec91817_1777_1_153 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_154 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775225832659434953261234) (instOfNatNat (nat_lit 161775225832659434953261234)))

@[reducible] noncomputable def ec91817_1777_1_155 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_49 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_49

@[reducible] noncomputable def ec91817_1777_1_156 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))

@[reducible] noncomputable def ec91817_1777_1_157 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 471884537153532474366329239) (instOfNatNat (nat_lit 471884537153532474366329239)))

@[reducible] noncomputable def ec91817_1777_1_158 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 458884378152807472893328116) (instOfNatNat (nat_lit 458884378152807472893328116)))

@[reducible] noncomputable def ec91817_1777_1_159 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 42888608794655816846556885) (instOfNatNat (nat_lit 42888608794655816846556885)))

@[reducible] noncomputable def ec91817_1777_1_160 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 456884355152711472733328050) (instOfNatNat (nat_lit 456884355152711472733328050)))

@[reducible] noncomputable def ec91817_1777_1_161 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 11464407368255058711314872) (instOfNatNat (nat_lit 11464407368255058711314872)))

@[reducible] noncomputable def ec91817_1777_1_162 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))

@[reducible] noncomputable def ec91817_1777_1_163 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_164 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775225832663434959261219) (instOfNatNat (nat_lit 161775225832663434959261219)))

@[reducible] noncomputable def ec91817_1777_1_165 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_44

@[reducible] noncomputable def ec91817_1777_1_166 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet)) → OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet)) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))

@[reducible] noncomputable def ec91817_1777_1_167 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_42 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_168 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 610393006326847924285333219) (instOfNatNat (nat_lit 610393006326847924285333219)))

@[reducible] noncomputable def ec91817_1777_1_169 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat ec91817_1777_1_4 OAI.NumberTheory.EffectiveVojta.instNamedNat

@[reducible] noncomputable def ec91817_1777_1_170 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec91817_1777_1_78

@[reducible] noncomputable def ec91817_1777_1_171 :
    OAI.NumberTheory.EffectiveVojta.Tag → OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775216832586434758261055) (instOfNatNat (nat_lit 161775216832586434758261055))))

theorem ec91817_1777_1_172 :
    Nonempty.{1} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) :=
  ec91817_1777_1_149 OAI.EcAux.ecaux_0d7a4640ef

theorem ec91817_1777_1_173 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0}

@[reducible] noncomputable def ec91817_1777_1_174 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_72 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_72

theorem ec91817_1777_1_175 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @instNonemptyProd.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec91817_1777_1_4

@[reducible] noncomputable def ec91817_1777_1_176 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Int ec91817_1777_1_19 OAI.NumberTheory.EffectiveVojta.instNamedInt

@[reducible] noncomputable def ec91817_1777_1_177 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_82 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_178 :
    Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) :=
  ec91817_1777_1_60 OAI.EcAux.ecaux_894c3c9f36 OAI.EcAux.ecaux_a6b102c6d6

theorem ec91817_1777_1_179 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) :=
  ec91817_1777_1_61 (show Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) from inferInstance) OAI.EcAux.ecaux_3930ca6096

theorem ec91817_1777_1_180 :
    Nonempty.{1} (List.{0} Nat) :=
  @instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec91817_1777_1_4

@[reducible] noncomputable def ec91817_1777_1_181 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_64

@[reducible] noncomputable def ec91817_1777_1_182 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 ec91817_1777_1_49

theorem ec91817_1777_1_183 :
    Nonempty.{1} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) :=
  ec91817_1777_1_127 OAI.EcAux.ecaux_992a4b0304

@[reducible] noncomputable def ec91817_1777_1_184 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_82 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_185 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  ec91817_1777_1_76 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) from inferInstance) (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_186 :
    OAI.NumberTheory.EffectiveVojta.Tag → OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505))))

@[reducible] noncomputable def ec91817_1777_1_187 :
    SubNegZeroMonoid.{0} Real :=
  @SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))

@[reducible] noncomputable def ec91817_1777_1_188 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_72

@[reducible] noncomputable def ec91817_1777_1_189 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))

@[reducible] noncomputable def ec91817_1777_1_190 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) → OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff))

@[reducible] noncomputable def ec91817_1777_1_191 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Bool ec91817_1777_1_8 OAI.NumberTheory.EffectiveVojta.instNamedBool

theorem ec91817_1777_1_192 :
    Nonempty.{1} (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) :=
  @instNonemptyProd.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) ec91817_1777_1_8 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_193 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))) → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet)))

@[reducible] noncomputable def ec91817_1777_1_194 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_140 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_140

@[reducible] noncomputable def ec91817_1777_1_195 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.place.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instField) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.numberField

@[reducible] noncomputable def ec91817_1777_1_196 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_88 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_88

@[reducible] noncomputable def ec91817_1777_1_197 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instField) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.numberField

theorem ec91817_1777_1_198 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.Params → Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))) OAI.NumberTheory.EffectiveVojta.Algorithm.Params) :=
  @instNonemptyProd.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))) OAI.NumberTheory.EffectiveVojta.Algorithm.Params

theorem ec91817_1777_1_199 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec91817_1777_1_13 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))

@[reducible] noncomputable def ec91817_1777_1_200 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 ec91817_1777_1_72

theorem ec91817_1777_1_201 :
    Nonempty.{1} (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  ec91817_1777_1_175 OAI.EcAux.ecaux_7eb238c356

theorem ec91817_1777_1_202 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  ec91817_1777_1_173 OAI.EcAux.ecaux_288cecd0a7

@[reducible] noncomputable def ec91817_1777_1_203 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_113 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_113

@[reducible] noncomputable def ec91817_1777_1_204 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_82 ec91817_1777_1_21

@[reducible] noncomputable def ec91817_1777_1_205 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_49

@[reducible] noncomputable def ec91817_1777_1_206 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_45 OAI.EcAux.ecaux_1a318cdc03 ec91817_1777_1_2

@[reducible] noncomputable def ec91817_1777_1_207 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_129 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_129

@[reducible] noncomputable def ec91817_1777_1_208 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_153 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_153

@[reducible] noncomputable def ec91817_1777_1_209 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 ec91817_1777_1_66

@[reducible] noncomputable def ec91817_1777_1_210 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_169

@[reducible] noncomputable def ec91817_1777_1_211 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_31 OAI.EcAux.ecaux_0d7a4640ef ec91817_1777_1_78

@[reducible] noncomputable def ec91817_1777_1_212 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_182 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_182

@[reducible] noncomputable def ec91817_1777_1_213 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_181 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_214 :
    Nonempty.{1} (Prod.{0, 0} Int Nat) :=
  @instNonemptyProd.{0, 0} Int Nat ec91817_1777_1_19 ec91817_1777_1_4

@[reducible] noncomputable def ec91817_1777_1_215 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_176

@[reducible] noncomputable def ec91817_1777_1_216 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_181 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_217 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_31 OAI.EcAux.ecaux_1e92425526 ec91817_1777_1_78

@[reducible] noncomputable def ec91817_1777_1_218 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_169

theorem ec91817_1777_1_219 :
    Nonempty.{1} (Prod.{0, 0} Nat Int) :=
  @instNonemptyProd.{0, 0} Nat Int ec91817_1777_1_4 ec91817_1777_1_19

@[reducible] noncomputable def ec91817_1777_1_220 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_72

@[reducible] noncomputable def ec91817_1777_1_221 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.Mode OAI.EcAux.ecaux_a6b102c6d6 ec91817_1777_1_63

@[reducible] noncomputable def ec91817_1777_1_222 :
    NegZeroClass.{0} Real :=
  @SubNegZeroMonoid.toNegZeroClass.{0} Real ec91817_1777_1_187

@[reducible] noncomputable def ec91817_1777_1_223 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_188 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_224 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet)) :=
  ec91817_1777_1_96 ec91817_1777_1_24

@[reducible] noncomputable def ec91817_1777_1_225 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_191 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_191

@[reducible] noncomputable def ec91817_1777_1_226 :
    Primcodable.{0} (Prod.{0, 0} Int Nat) :=
  @Primcodable.prod.{0, 0} Int Nat ec91817_1777_1_32 ec91817_1777_1_9

@[reducible] noncomputable def ec91817_1777_1_227 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat OAI.NumberTheory.EffectiveVojta.RatCode OAI.NumberTheory.EffectiveVojta.instNamedNat ec91817_1777_1_78

@[reducible] noncomputable def ec91817_1777_1_228 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_191

@[reducible] noncomputable def ec91817_1777_1_229 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_169

theorem ec91817_1777_1_230 :
    Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) :=
  @instNonemptyProd.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat OAI.EcAux.ecaux_59fe2dc9d4 ec91817_1777_1_4

@[reducible] noncomputable def ec91817_1777_1_231 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 ec91817_1777_1_116

@[reducible] noncomputable def ec91817_1777_1_232 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_181 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_233 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Coeff ec91817_1777_1_170

@[reducible] noncomputable def ec91817_1777_1_234 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_188 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_235 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))) :=
  @ec91817_1777_1_23 (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) from inferInstance) OAI.EcAux.ecaux_b0fedb0b40

@[reducible] noncomputable def ec91817_1777_1_236 :
    Primcodable.{0} (Prod.{0, 0} Nat Int) :=
  @Primcodable.prod.{0, 0} Nat Int ec91817_1777_1_9 ec91817_1777_1_32

theorem ec91817_1777_1_237 :
    ∀ (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf ec91817_1777_1_75) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf ec91817_1777_1_75 c) :=
  @OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf ec91817_1777_1_75

@[reducible] noncomputable def ec91817_1777_1_238 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_153

@[reducible] noncomputable def ec91817_1777_1_239 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_58 ec91817_1777_1_148

@[reducible] noncomputable def ec91817_1777_1_240 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))

@[reducible] noncomputable def ec91817_1777_1_241 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 ec91817_1777_1_153

@[reducible] noncomputable def ec91817_1777_1_242 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_42 (ec91817_1777_1_46 (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World))

@[reducible] noncomputable def ec91817_1777_1_243 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_102

@[reducible] noncomputable def ec91817_1777_1_244 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_104

@[reducible] noncomputable def ec91817_1777_1_245 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_123 ec91817_1777_1_34

@[reducible] noncomputable def ec91817_1777_1_246 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_137

@[reducible] noncomputable def ec91817_1777_1_247 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 ec91817_1777_1_141

@[reducible] noncomputable def ec91817_1777_1_248 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197

@[reducible] noncomputable def ec91817_1777_1_249 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 ec91817_1777_1_111

@[reducible] noncomputable def ec91817_1777_1_250 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_89

@[reducible] noncomputable def ec91817_1777_1_251 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_88

@[reducible] noncomputable def ec91817_1777_1_252 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_88

theorem ec91817_1777_1_253 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))) :=
  ec91817_1777_1_100 OAI.EcAux.ecaux_b0422d0971 ec91817_1777_1_30

@[reducible] noncomputable def ec91817_1777_1_254 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_195

@[reducible] noncomputable def ec91817_1777_1_255 :
    (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf ec91817_1777_1_75) c) :=
  @OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf ec91817_1777_1_75

@[reducible] noncomputable def ec91817_1777_1_256 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_197

@[reducible] noncomputable def ec91817_1777_1_257 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_113

@[reducible] noncomputable def ec91817_1777_1_258 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_206

@[reducible] noncomputable def ec91817_1777_1_259 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 ec91817_1777_1_95

@[reducible] noncomputable def ec91817_1777_1_260 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_91

@[reducible] noncomputable def ec91817_1777_1_261 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_165 ec91817_1777_1_44

@[reducible] noncomputable def ec91817_1777_1_262 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 ec91817_1777_1_93

@[reducible] noncomputable def ec91817_1777_1_263 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 ec91817_1777_1_129

@[reducible] noncomputable def ec91817_1777_1_264 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 ec91817_1777_1_177

@[reducible] noncomputable def ec91817_1777_1_265 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_163

theorem ec91817_1777_1_266 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  ec91817_1777_1_199 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) from inferInstance) OAI.EcAux.ecaux_0ad9b209c1

@[reducible] noncomputable def ec91817_1777_1_267 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_200 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_200

@[reducible] noncomputable def ec91817_1777_1_268 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 ec91817_1777_1_167

@[reducible] noncomputable def ec91817_1777_1_269 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf ec91817_1777_1_75

@[reducible] noncomputable def ec91817_1777_1_270 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_130 ec91817_1777_1_56

@[reducible] noncomputable def ec91817_1777_1_271 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_217

@[reducible] noncomputable def ec91817_1777_1_272 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec91817_1777_1_226

@[reducible] noncomputable def ec91817_1777_1_273 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_82 ec91817_1777_1_137

@[reducible] noncomputable def ec91817_1777_1_274 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_215 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_275 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_228 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_276 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_191

@[reducible] noncomputable def ec91817_1777_1_277 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_11 OAI.EcAux.ecaux_b0422d0971 ec91817_1777_1_170

@[reducible] noncomputable def ec91817_1777_1_278 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 ec91817_1777_1_204

@[reducible] noncomputable def ec91817_1777_1_279 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_11 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) from inferInstance) ec91817_1777_1_170

@[reducible] noncomputable def ec91817_1777_1_280 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_11 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) from inferInstance) ec91817_1777_1_170

@[reducible] noncomputable def ec91817_1777_1_281 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_11 OAI.EcAux.ecaux_86d2d9798c ec91817_1777_1_170

@[reducible] noncomputable def ec91817_1777_1_282 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_259 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_259

@[reducible] noncomputable def ec91817_1777_1_283 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269

@[reducible] noncomputable def ec91817_1777_1_284 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_246 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_246

@[reducible] noncomputable def ec91817_1777_1_285 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_256 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_286 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_251 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_251

@[reducible] noncomputable def ec91817_1777_1_287 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_241 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_241

@[reducible] noncomputable def ec91817_1777_1_288 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 ec91817_1777_1_197

@[reducible] noncomputable def ec91817_1777_1_289 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_263 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_263

@[reducible] noncomputable def ec91817_1777_1_290 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_197

@[reducible] noncomputable def ec91817_1777_1_291 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_181 ec91817_1777_1_79

@[reducible] noncomputable def ec91817_1777_1_292 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  @OAI.NumberTheory.EffectiveVojta.Fam.tag.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269

@[reducible] noncomputable def ec91817_1777_1_293 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269

@[reducible] noncomputable def ec91817_1777_1_294 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_254 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_295 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_188 ec91817_1777_1_72

@[reducible] noncomputable def ec91817_1777_1_296 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_256 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_297 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_247 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_247

@[reducible] noncomputable def ec91817_1777_1_298 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_254 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_299 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_257 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_257

@[reducible] noncomputable def ec91817_1777_1_300 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_82 ec91817_1777_1_177

@[reducible] noncomputable def ec91817_1777_1_301 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_250 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_250

theorem ec91817_1777_1_302 :
    Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch OAI.NumberTheory.EffectiveVojta.Packet))) OAI.NumberTheory.EffectiveVojta.Algorithm.Params) :=
  ec91817_1777_1_198 ec91817_1777_1_18 (show Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) from inferInstance)

@[reducible] noncomputable def ec91817_1777_1_303 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_254 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec91817_1777_1_304 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  ec91817_1777_1_50 ec91817_1777_1_214

@[reducible] noncomputable def ec91817_1777_1_305 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_11 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) from inferInstance) ec91817_1777_1_170)

@[reducible] noncomputable def ec91817_1777_1_306 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_280

theorem ec91817_1777_1_307 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) → Nonempty.{1} (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @instNonemptyProd.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec91817_1777_1_4

@[reducible] noncomputable def ec91817_1777_1_308 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_82 ec91817_1777_1_204

@[reducible] noncomputable def ec91817_1777_1_309 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 ec91817_1777_1_269

@[reducible] noncomputable def ec91817_1777_1_310 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Coeff ec91817_1777_1_272

@[reducible] noncomputable def ec91817_1777_1_311 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_279

@[reducible] noncomputable def ec91817_1777_1_312 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_112 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf)

@[reducible] noncomputable def ec91817_1777_1_313 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_82 ec91817_1777_1_205

@[reducible] noncomputable def ec91817_1777_1_314 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_279

@[reducible] noncomputable def ec91817_1777_1_315 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_259

@[reducible] noncomputable def ec91817_1777_1_316 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_42 ec91817_1777_1_261

@[reducible] noncomputable def ec91817_1777_1_317 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_45 ec91817_1777_1_180 ec91817_1777_1_2

@[reducible] noncomputable def ec91817_1777_1_318 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec91817_1777_1_2 ec91817_1777_1_170

theorem ec91817_1777_1_319 :
    Nonempty.{1} (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  ec91817_1777_1_307 OAI.EcAux.ecaux_23883a0dc7

@[reducible] noncomputable def ec91817_1777_1_320 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.mk.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 309666120180224125453370141) (instOfNatNat (nat_lit 309666120180224125453370141)))) (fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @AlgebraicClosure.{0} Rat Rat.instField) (@OAI.EcAux.ecaux_7d837eaab0.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_321 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 ec91817_1777_1_269

@[reducible] noncomputable def ec91817_1777_1_322 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_269

@[reducible] noncomputable def ec91817_1777_1_323 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_268

@[reducible] noncomputable def ec91817_1777_1_324 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_54 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) from inferInstance) ec91817_1777_1_233

@[reducible] noncomputable def ec91817_1777_1_325 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_293 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_326 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 ec91817_1777_1_273

@[reducible] noncomputable def ec91817_1777_1_327 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_49 ec91817_1777_1_204

@[reducible] noncomputable def ec91817_1777_1_328 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_288 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_288

@[reducible] noncomputable def ec91817_1777_1_329 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_58 ec91817_1777_1_270

@[reducible] noncomputable def ec91817_1777_1_330 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 ec91817_1777_1_245

@[reducible] noncomputable def ec91817_1777_1_331 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 ec91817_1777_1_269

@[reducible] noncomputable def ec91817_1777_1_332 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_311

@[reducible] noncomputable def ec91817_1777_1_333 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_85 OAI.EcAux.ecaux_894c3c9f36 ec91817_1777_1_227

@[reducible] noncomputable def ec91817_1777_1_334 :
    Primcodable.{0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @Primcodable.prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode ec91817_1777_1_9 ec91817_1777_1_226

@[reducible] noncomputable def ec91817_1777_1_335 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_17 ec91817_1777_1_300

@[reducible] noncomputable def ec91817_1777_1_336 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_130 ec91817_1777_1_239

@[reducible] noncomputable def ec91817_1777_1_337 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) ec91817_1777_1_77 ec91817_1777_1_170

@[reducible] noncomputable def ec91817_1777_1_338 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320

@[reducible] noncomputable def ec91817_1777_1_339 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_176 ec91817_1777_1_169

@[reducible] noncomputable def ec91817_1777_1_340 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_254 ec91817_1777_1_140

@[reducible] noncomputable def ec91817_1777_1_341 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_188 ec91817_1777_1_213

@[reducible] noncomputable def ec91817_1777_1_342 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_123 ec91817_1777_1_262

@[reducible] noncomputable def ec91817_1777_1_343 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_123 ec91817_1777_1_238

@[reducible] noncomputable def ec91817_1777_1_344 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_258 ec91817_1777_1_116

@[reducible] noncomputable def ec91817_1777_1_345 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_295

@[reducible] noncomputable def ec91817_1777_1_346 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_130 ec91817_1777_1_244

@[reducible] noncomputable def ec91817_1777_1_347 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_165 ec91817_1777_1_242

@[reducible] noncomputable def ec91817_1777_1_348 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_165 ec91817_1777_1_243

@[reducible] noncomputable def ec91817_1777_1_349 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_42 ec91817_1777_1_298

@[reducible] noncomputable def ec91817_1777_1_350 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320

@[reducible] noncomputable def ec91817_1777_1_351 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_210 ec91817_1777_1_176

@[reducible] noncomputable def ec91817_1777_1_352 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_213 ec91817_1777_1_72

@[reducible] noncomputable def ec91817_1777_1_353 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_188 ec91817_1777_1_234

@[reducible] noncomputable def ec91817_1777_1_354 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_320

@[reducible] noncomputable def ec91817_1777_1_355 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_332 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_356 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_305 ec91817_1777_1_49

@[reducible] noncomputable def ec91817_1777_1_357 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_112 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instField) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instField) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.numberField)

@[reducible] noncomputable def ec91817_1777_1_358 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_350

@[reducible] noncomputable def ec91817_1777_1_359 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_317

@[reducible] noncomputable def ec91817_1777_1_360 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_317 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_361 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_315

@[reducible] noncomputable def ec91817_1777_1_362 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_323

@[reducible] noncomputable def ec91817_1777_1_363 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_210 ec91817_1777_1_211

@[reducible] noncomputable def ec91817_1777_1_364 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_52 ec91817_1777_1_320

@[reducible] noncomputable def ec91817_1777_1_365 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_54 ec91817_1777_1_80 ec91817_1777_1_233

@[reducible] noncomputable def ec91817_1777_1_366 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_353 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_353

@[reducible] noncomputable def ec91817_1777_1_367 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_35 ec91817_1777_1_320

@[reducible] noncomputable def ec91817_1777_1_368 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_256 ec91817_1777_1_197

@[reducible] noncomputable def ec91817_1777_1_369 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_320

@[reducible] noncomputable def ec91817_1777_1_370 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat Int) ec91817_1777_1_219 ec91817_1777_1_63

@[reducible] noncomputable def ec91817_1777_1_371 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode ec91817_1777_1_227 ec91817_1777_1_63

@[reducible] noncomputable def ec91817_1777_1_372 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_188 ec91817_1777_1_295

@[reducible] noncomputable def ec91817_1777_1_373 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Int Nat) ec91817_1777_1_214 ec91817_1777_1_78

@[reducible] noncomputable def ec91817_1777_1_374 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec91817_1777_1_318

@[reducible] noncomputable def ec91817_1777_1_375 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_358 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_376 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_218 ec91817_1777_1_218

@[reducible] noncomputable def ec91817_1777_1_377 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_349

@[reducible] noncomputable def ec91817_1777_1_378 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_358 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_379 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_337

@[reducible] noncomputable def ec91817_1777_1_380 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_312 ec91817_1777_1_74

@[reducible] noncomputable def ec91817_1777_1_381 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec91817_1777_1_70 ec91817_1777_1_272

@[reducible] noncomputable def ec91817_1777_1_382 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_337 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_383 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_372 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_372

@[reducible] noncomputable def ec91817_1777_1_384 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_92 OAI.EcAux.ecaux_288cecd0a7 ec91817_1777_1_318

@[reducible] noncomputable def ec91817_1777_1_385 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_206 ec91817_1777_1_281

@[reducible] noncomputable def ec91817_1777_1_386 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_85 ec91817_1777_1_172 ec91817_1777_1_227

@[reducible] noncomputable def ec91817_1777_1_387 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly ec91817_1777_1_374

@[reducible] noncomputable def ec91817_1777_1_388 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_256 ec91817_1777_1_296

@[reducible] noncomputable def ec91817_1777_1_389 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_365 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_390 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_298 ec91817_1777_1_197

@[reducible] noncomputable def ec91817_1777_1_391 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_256 ec91817_1777_1_298

@[reducible] noncomputable def ec91817_1777_1_392 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_293 ec91817_1777_1_269

@[reducible] noncomputable def ec91817_1777_1_393 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_365

@[reducible] noncomputable def ec91817_1777_1_394 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_58 ec91817_1777_1_362

@[reducible] noncomputable def ec91817_1777_1_395 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_368

@[reducible] noncomputable def ec91817_1777_1_396 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_42 ec91817_1777_1_361

@[reducible] noncomputable def ec91817_1777_1_397 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_370

@[reducible] noncomputable def ec91817_1777_1_398 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_373 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_399 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_6 OAI.EcAux.ecaux_60c75b223a ec91817_1777_1_374

@[reducible] noncomputable def ec91817_1777_1_400 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_15 (show Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) from inferInstance) ec91817_1777_1_371

@[reducible] noncomputable def ec91817_1777_1_401 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat OAI.NumberTheory.EffectiveVojta.Poly OAI.NumberTheory.EffectiveVojta.instNamedNat ec91817_1777_1_374

@[reducible] noncomputable def ec91817_1777_1_402 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_370 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_403 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_384

@[reducible] noncomputable def ec91817_1777_1_404 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_6 (show Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) from inferInstance) ec91817_1777_1_374

@[reducible] noncomputable def ec91817_1777_1_405 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_6 OAI.EcAux.ecaux_992a4b0304 ec91817_1777_1_374

@[reducible] noncomputable def ec91817_1777_1_406 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_232 ec91817_1777_1_295

@[reducible] noncomputable def ec91817_1777_1_407 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_188 ec91817_1777_1_352

@[reducible] noncomputable def ec91817_1777_1_408 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_388 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_388

@[reducible] noncomputable def ec91817_1777_1_409 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_271 ec91817_1777_1_271

@[reducible] noncomputable def ec91817_1777_1_410 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_392 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_392

@[reducible] noncomputable def ec91817_1777_1_411 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_399

@[reducible] noncomputable def ec91817_1777_1_412 :
    Primcodable.{0} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec91817_1777_1_381

@[reducible] noncomputable def ec91817_1777_1_413 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_229 ec91817_1777_1_339

@[reducible] noncomputable def ec91817_1777_1_414 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_386 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_415 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_6 (show Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) from inferInstance) ec91817_1777_1_374)

@[reducible] noncomputable def ec91817_1777_1_416 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_386

@[reducible] noncomputable def ec91817_1777_1_417 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_215 ec91817_1777_1_351

@[reducible] noncomputable def ec91817_1777_1_418 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_404

@[reducible] noncomputable def ec91817_1777_1_419 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_399

@[reducible] noncomputable def ec91817_1777_1_420 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) OAI.NumberTheory.EffectiveVojta.instNamedNat ec91817_1777_1_387

@[reducible] noncomputable def ec91817_1777_1_421 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_92 ec91817_1777_1_131 ec91817_1777_1_318

@[reducible] noncomputable def ec91817_1777_1_422 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_293 ec91817_1777_1_322

@[reducible] noncomputable def ec91817_1777_1_423 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_55 OAI.EcAux.ecaux_7eb238c356 ec91817_1777_1_387

@[reducible] noncomputable def ec91817_1777_1_424 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_42 ec91817_1777_1_396

@[reducible] noncomputable def ec91817_1777_1_425 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_55 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) from inferInstance) ec91817_1777_1_387

@[reducible] noncomputable def ec91817_1777_1_426 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_55 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) from inferInstance) ec91817_1777_1_387

@[reducible] noncomputable def ec91817_1777_1_427 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_357 ec91817_1777_1_153

@[reducible] noncomputable def ec91817_1777_1_428 :
    @OAI.NumberTheory.EffectiveVojta.Embeds.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instField) ec91817_1777_1_269 ec91817_1777_1_255 → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_112 ec91817_1777_1_269 ec91817_1777_1_255

@[reducible] noncomputable def ec91817_1777_1_429 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_42 ec91817_1777_1_394

@[reducible] noncomputable def ec91817_1777_1_430 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_333 ec91817_1777_1_221

@[reducible] noncomputable def ec91817_1777_1_431 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_15 OAI.EcAux.ecaux_770f0f5855 ec91817_1777_1_371) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_432 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_419

@[reducible] noncomputable def ec91817_1777_1_433 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly ec91817_1777_1_412

@[reducible] noncomputable def ec91817_1777_1_434 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_55 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) from inferInstance) ec91817_1777_1_387)

@[reducible] noncomputable def ec91817_1777_1_435 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_425

@[reducible] noncomputable def ec91817_1777_1_436 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_425

@[reducible] noncomputable def ec91817_1777_1_437 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_332 ec91817_1777_1_311

@[reducible] noncomputable def ec91817_1777_1_438 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_256 ec91817_1777_1_368

@[reducible] noncomputable def ec91817_1777_1_439 :
    Primcodable.{0} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) :=
  @Primcodable.prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode ec91817_1777_1_334 ec91817_1777_1_236

@[reducible] noncomputable def ec91817_1777_1_440 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_211 ec91817_1777_1_363

@[reducible] noncomputable def ec91817_1777_1_441 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_432 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_442 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_229 ec91817_1777_1_376

@[reducible] noncomputable def ec91817_1777_1_443 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat ec91817_1777_1_401 OAI.NumberTheory.EffectiveVojta.instNamedNat

@[reducible] noncomputable def ec91817_1777_1_444 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_84 OAI.EcAux.ecaux_59fe2dc9d4 ec91817_1777_1_401

@[reducible] noncomputable def ec91817_1777_1_445 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_338 ec91817_1777_1_320

@[reducible] noncomputable def ec91817_1777_1_446 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_421

@[reducible] noncomputable def ec91817_1777_1_447 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_14 OAI.EcAux.ecaux_0b14131b9d ec91817_1777_1_420

@[reducible] noncomputable def ec91817_1777_1_448 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_14 (show Nonempty.{1} (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) from inferInstance) ec91817_1777_1_420

@[reducible] noncomputable def ec91817_1777_1_449 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_55 ec91817_1777_1_83 ec91817_1777_1_387

@[reducible] noncomputable def ec91817_1777_1_450 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_438 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_438

@[reducible] noncomputable def ec91817_1777_1_451 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_421 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_452 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_424

@[reducible] noncomputable def ec91817_1777_1_453 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_429

@[reducible] noncomputable def ec91817_1777_1_454 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_314 ec91817_1777_1_355

@[reducible] noncomputable def ec91817_1777_1_455 :
    Primcodable.{0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Primcodable.prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly ec91817_1777_1_9 ec91817_1777_1_412

theorem ec91817_1777_1_456 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  ec91817_1777_1_173 (ec91817_1777_1_48 ec91817_1777_1_180 ec91817_1777_1_304)

@[reducible] noncomputable def ec91817_1777_1_457 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_294 ec91817_1777_1_368

@[reducible] noncomputable def ec91817_1777_1_458 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_210 ec91817_1777_1_405

@[reducible] noncomputable def ec91817_1777_1_459 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_445 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_445

@[reducible] noncomputable def ec91817_1777_1_460 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_358 ec91817_1777_1_320

@[reducible] noncomputable def ec91817_1777_1_461 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_447

@[reducible] noncomputable def ec91817_1777_1_462 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.cost.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 ec91817_1777_1_255 ec91817_1777_1_237

@[reducible] noncomputable def ec91817_1777_1_463 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_448

theorem ec91817_1777_1_464 :
    ∀ (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 c) (ec91817_1777_1_255 c))))) :=
  @OAI.NumberTheory.EffectiveVojta.Transfer.Galois.gal._proof_1.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 ec91817_1777_1_255 ec91817_1777_1_237

@[reducible] noncomputable def ec91817_1777_1_465 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Transfer.Galois.gal.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 ec91817_1777_1_255 ec91817_1777_1_237

@[reducible] noncomputable def ec91817_1777_1_466 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.place.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 ec91817_1777_1_255 ec91817_1777_1_237

@[reducible] noncomputable def ec91817_1777_1_467 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_256 ec91817_1777_1_390

@[reducible] noncomputable def ec91817_1777_1_468 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_428 (@OAI.NumberTheory.EffectiveVojta.Transfer.transfer_of_integerJacobianBound._proof_1.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf))

@[reducible] noncomputable def ec91817_1777_1_469 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) ec91817_1777_1_178 ec91817_1777_1_371

@[reducible] noncomputable def ec91817_1777_1_470 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.hom.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field ec91817_1777_1_269 ec91817_1777_1_255 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf ec91817_1777_1_75)

@[reducible] noncomputable def ec91817_1777_1_471 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_445

@[reducible] noncomputable def ec91817_1777_1_472 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_293 ec91817_1777_1_392

@[reducible] noncomputable def ec91817_1777_1_473 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_338 ec91817_1777_1_369

@[reducible] noncomputable def ec91817_1777_1_474 :
    Primcodable.{0} (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @Primcodable.prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec91817_1777_1_9 ec91817_1777_1_433

@[reducible] noncomputable def ec91817_1777_1_475 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_415 ec91817_1777_1_231

@[reducible] noncomputable def ec91817_1777_1_476 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_465

@[reducible] noncomputable def ec91817_1777_1_477 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_462

@[reducible] noncomputable def ec91817_1777_1_478 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_190 ec91817_1777_1_202 ec91817_1777_1_374

@[reducible] noncomputable def ec91817_1777_1_479 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_466

@[reducible] noncomputable def ec91817_1777_1_480 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_462 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_462

@[reducible] noncomputable def ec91817_1777_1_481 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_358 ec91817_1777_1_350

@[reducible] noncomputable def ec91817_1777_1_482 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_281 ec91817_1777_1_385

@[reducible] noncomputable def ec91817_1777_1_483 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_461 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_484 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_449 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_485 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_449

@[reducible] noncomputable def ec91817_1777_1_486 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_229 ec91817_1777_1_417

@[reducible] noncomputable def ec91817_1777_1_487 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_215 ec91817_1777_1_413

@[reducible] noncomputable def ec91817_1777_1_488 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_418 ec91817_1777_1_264

theorem ec91817_1777_1_489 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  ec91817_1777_1_40 ec91817_1777_1_456

@[reducible] noncomputable def ec91817_1777_1_490 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_217 ec91817_1777_1_409

@[reducible] noncomputable def ec91817_1777_1_491 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_84 ec91817_1777_1_183 ec91817_1777_1_401

@[reducible] noncomputable def ec91817_1777_1_492 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_477 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_493 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_472 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_472

@[reducible] noncomputable def ec91817_1777_1_494 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_470

@[reducible] noncomputable def ec91817_1777_1_495 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_479 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_496 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_479 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_497 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_462

@[reducible] noncomputable def ec91817_1777_1_498 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_338 ec91817_1777_1_375

@[reducible] noncomputable def ec91817_1777_1_499 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_479 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_500 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_477 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_501 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_469 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_502 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_221 ec91817_1777_1_430

@[reducible] noncomputable def ec91817_1777_1_503 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.CutSolver.Answer (show Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) from inferInstance) ec91817_1777_1_443) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_504 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_469

@[reducible] noncomputable def ec91817_1777_1_505 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_434 ec91817_1777_1_264

@[reducible] noncomputable def ec91817_1777_1_506 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_444 ec91817_1777_1_169

@[reducible] noncomputable def ec91817_1777_1_507 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_478

@[reducible] noncomputable def ec91817_1777_1_508 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_478 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_509 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_229 ec91817_1777_1_440

@[reducible] noncomputable def ec91817_1777_1_510 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_479 ec91817_1777_1_64

@[reducible] noncomputable def ec91817_1777_1_511 :
    Primcodable.{0} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) :=
  @Primcodable.prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat ec91817_1777_1_455 ec91817_1777_1_9

@[reducible] noncomputable def ec91817_1777_1_512 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_435 ec91817_1777_1_278

@[reducible] noncomputable def ec91817_1777_1_513 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_491

@[reducible] noncomputable def ec91817_1777_1_514 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_188 ec91817_1777_1_462

@[reducible] noncomputable def ec91817_1777_1_515 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_491 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_516 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_314 ec91817_1777_1_437

@[reducible] noncomputable def ec91817_1777_1_517 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_479 ec91817_1777_1_195

@[reducible] noncomputable def ec91817_1777_1_518 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_256 ec91817_1777_1_462

@[reducible] noncomputable def ec91817_1777_1_519 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_463 ec91817_1777_1_264

@[reducible] noncomputable def ec91817_1777_1_520 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_258 ec91817_1777_1_460

@[reducible] noncomputable def ec91817_1777_1_521 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_305 ec91817_1777_1_445

@[reducible] noncomputable def ec91817_1777_1_522 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_258 ec91817_1777_1_482

@[reducible] noncomputable def ec91817_1777_1_523 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_293 ec91817_1777_1_462

@[reducible] noncomputable def ec91817_1777_1_524 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec91817_1777_1_201 ec91817_1777_1_420)

@[reducible] noncomputable def ec91817_1777_1_525 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) ec91817_1777_1_230 ec91817_1777_1_443

@[reducible] noncomputable def ec91817_1777_1_526 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_338 ec91817_1777_1_445

@[reducible] noncomputable def ec91817_1777_1_527 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_523 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_523

@[reducible] noncomputable def ec91817_1777_1_528 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec91817_1777_1_16 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec91817_1777_1_387 ec91817_1777_1_387

@[reducible] noncomputable def ec91817_1777_1_529 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_229 ec91817_1777_1_506

@[reducible] noncomputable def ec91817_1777_1_530 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_338 ec91817_1777_1_460

@[reducible] noncomputable def ec91817_1777_1_531 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_526 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_526

@[reducible] noncomputable def ec91817_1777_1_532 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_479 ec91817_1777_1_325

@[reducible] noncomputable def ec91817_1777_1_533 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_403 ec91817_1777_1_403

@[reducible] noncomputable def ec91817_1777_1_534 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_494 ec91817_1777_1_309

@[reducible] noncomputable def ec91817_1777_1_535 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_525 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_536 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_338 ec91817_1777_1_481

@[reducible] noncomputable def ec91817_1777_1_537 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_358 ec91817_1777_1_471

@[reducible] noncomputable def ec91817_1777_1_538 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_432 ec91817_1777_1_419

@[reducible] noncomputable def ec91817_1777_1_539 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_436 ec91817_1777_1_425

@[reducible] noncomputable def ec91817_1777_1_540 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_333 ec91817_1777_1_502

@[reducible] noncomputable def ec91817_1777_1_541 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_411 ec91817_1777_1_441

@[reducible] noncomputable def ec91817_1777_1_542 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_189 OAI.EcAux.ecaux_0ad9b209c1 ec91817_1777_1_528

@[reducible] noncomputable def ec91817_1777_1_543 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_476 ec91817_1777_1_392

@[reducible] noncomputable def ec91817_1777_1_544 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_405 ec91817_1777_1_458

@[reducible] noncomputable def ec91817_1777_1_545 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_428 (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_269 ec91817_1777_1_255 ec91817_1777_1_237)

@[reducible] noncomputable def ec91817_1777_1_546 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec91817_1777_1_22 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec91817_1777_1_433 ec91817_1777_1_433

@[reducible] noncomputable def ec91817_1777_1_547 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_189 ec91817_1777_1_185 ec91817_1777_1_528

@[reducible] noncomputable def ec91817_1777_1_548 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_418 ec91817_1777_1_498

@[reducible] noncomputable def ec91817_1777_1_549 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_423 (ec91817_1777_1_210 ec91817_1777_1_423)

@[reducible] noncomputable def ec91817_1777_1_550 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_434 ec91817_1777_1_498

@[reducible] noncomputable def ec91817_1777_1_551 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_547

@[reducible] noncomputable def ec91817_1777_1_552 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_547 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_553 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_476 ec91817_1777_1_465

@[reducible] noncomputable def ec91817_1777_1_554 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_229 ec91817_1777_1_544

@[reducible] noncomputable def ec91817_1777_1_555 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_477 ec91817_1777_1_462

@[reducible] noncomputable def ec91817_1777_1_556 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_463 ec91817_1777_1_488

@[reducible] noncomputable def ec91817_1777_1_557 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_463 ec91817_1777_1_498

@[reducible] noncomputable def ec91817_1777_1_558 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_496 ec91817_1777_1_462

@[reducible] noncomputable def ec91817_1777_1_559 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_37 ec91817_1777_1_555

@[reducible] noncomputable def ec91817_1777_1_560 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_477 ec91817_1777_1_496

@[reducible] noncomputable def ec91817_1777_1_561 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_477 ec91817_1777_1_500

@[reducible] noncomputable def ec91817_1777_1_562 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_384 ec91817_1777_1_533

@[reducible] noncomputable def ec91817_1777_1_563 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_229 ec91817_1777_1_549

@[reducible] noncomputable def ec91817_1777_1_564 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_561 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_561

@[reducible] noncomputable def ec91817_1777_1_565 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_415 ec91817_1777_1_530

@[reducible] noncomputable def ec91817_1777_1_566 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_545 ec91817_1777_1_331

@[reducible] noncomputable def ec91817_1777_1_567 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_468 ec91817_1777_1_518

@[reducible] noncomputable def ec91817_1777_1_568 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_494 ec91817_1777_1_510

@[reducible] noncomputable def ec91817_1777_1_569 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_468 ec91817_1777_1_517

@[reducible] noncomputable def ec91817_1777_1_570 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_494 ec91817_1777_1_514

@[reducible] noncomputable def ec91817_1777_1_571 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec91817_1777_1_16 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec91817_1777_1_387 ec91817_1777_1_528

@[reducible] noncomputable def ec91817_1777_1_572 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_411 ec91817_1777_1_538

@[reducible] noncomputable def ec91817_1777_1_573 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_444 ec91817_1777_1_529

@[reducible] noncomputable def ec91817_1777_1_574 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_306 ec91817_1777_1_556

@[reducible] noncomputable def ec91817_1777_1_575 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_435 ec91817_1777_1_539

@[reducible] noncomputable def ec91817_1777_1_576 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_436 ec91817_1777_1_542

@[reducible] noncomputable def ec91817_1777_1_577 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_240 OAI.EcAux.ecaux_23883a0dc7 ec91817_1777_1_571

@[reducible] noncomputable def ec91817_1777_1_578 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedNat ec91817_1777_1_571

@[reducible] noncomputable def ec91817_1777_1_579 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Clause ec91817_1777_1_578

@[reducible] noncomputable def ec91817_1777_1_580 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Clause (show Nonempty.{1} (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) from inferInstance) ec91817_1777_1_578

@[reducible] noncomputable def ec91817_1777_1_581 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_26 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) from inferInstance) ec91817_1777_1_579

@[reducible] noncomputable def ec91817_1777_1_582 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_580

@[reducible] noncomputable def ec91817_1777_1_583 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_580

@[reducible] noncomputable def ec91817_1777_1_584 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_26 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) from inferInstance) ec91817_1777_1_579

@[reducible] noncomputable def ec91817_1777_1_585 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_463 ec91817_1777_1_548

@[reducible] noncomputable def ec91817_1777_1_586 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_26 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) from inferInstance) ec91817_1777_1_579

@[reducible] noncomputable def ec91817_1777_1_587 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec91817_1777_1_22 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec91817_1777_1_433 ec91817_1777_1_546

@[reducible] noncomputable def ec91817_1777_1_588 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_582

@[reducible] noncomputable def ec91817_1777_1_589 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_584

@[reducible] noncomputable def ec91817_1777_1_590 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_240 ec91817_1777_1_266 ec91817_1777_1_571

@[reducible] noncomputable def ec91817_1777_1_591 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_210 ec91817_1777_1_577

@[reducible] noncomputable def ec91817_1777_1_592 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_588 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_593 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) ec91817_1777_1_67 ec91817_1777_1_579

@[reducible] noncomputable def ec91817_1777_1_594 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_590 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_595 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_476 ec91817_1777_1_553

@[reducible] noncomputable def ec91817_1777_1_596 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_590

@[reducible] noncomputable def ec91817_1777_1_597 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_477 ec91817_1777_1_555

@[reducible] noncomputable def ec91817_1777_1_598 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_597 c) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.sym.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_597

@[reducible] noncomputable def ec91817_1777_1_599 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_593

@[reducible] noncomputable def ec91817_1777_1_600 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_593 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_601 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_495 ec91817_1777_1_555

@[reducible] noncomputable def ec91817_1777_1_602 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_477 ec91817_1777_1_558

@[reducible] noncomputable def ec91817_1777_1_603 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_306 ec91817_1777_1_585

@[reducible] noncomputable def ec91817_1777_1_604 :
    Primcodable.{0} (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @Primcodable.prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec91817_1777_1_9 ec91817_1777_1_587

@[reducible] noncomputable def ec91817_1777_1_605 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_583 ec91817_1777_1_335

@[reducible] noncomputable def ec91817_1777_1_606 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Clause ec91817_1777_1_604

@[reducible] noncomputable def ec91817_1777_1_607 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_581 ec91817_1777_1_335

@[reducible] noncomputable def ec91817_1777_1_608 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_435 ec91817_1777_1_575

@[reducible] noncomputable def ec91817_1777_1_609 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec91817_1777_1_319 ec91817_1777_1_578

@[reducible] noncomputable def ec91817_1777_1_610 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec91817_1777_1_579 ec91817_1777_1_387

@[reducible] noncomputable def ec91817_1777_1_611 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece ec91817_1777_1_610

@[reducible] noncomputable def ec91817_1777_1_612 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_609 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_613 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_609

@[reducible] noncomputable def ec91817_1777_1_614 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece OAI.EcAux.ecaux_c9100753df ec91817_1777_1_610

@[reducible] noncomputable def ec91817_1777_1_615 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.list.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_614

@[reducible] noncomputable def ec91817_1777_1_616 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_614

@[reducible] noncomputable def ec91817_1777_1_617 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_53 (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) from inferInstance) ec91817_1777_1_611

@[reducible] noncomputable def ec91817_1777_1_618 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_586 ec91817_1777_1_426

@[reducible] noncomputable def ec91817_1777_1_619 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) OAI.NumberTheory.EffectiveVojta.instNamedBool ec91817_1777_1_611

@[reducible] noncomputable def ec91817_1777_1_620 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_615

@[reducible] noncomputable def ec91817_1777_1_621 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_620 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_622 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_53 ec91817_1777_1_65 ec91817_1777_1_611

@[reducible] noncomputable def ec91817_1777_1_623 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec91817_1777_1_146 ec91817_1777_1_610

@[reducible] noncomputable def ec91817_1777_1_624 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_622

@[reducible] noncomputable def ec91817_1777_1_625 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_622 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_626 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_623 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_627 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_191 ec91817_1777_1_617

@[reducible] noncomputable def ec91817_1777_1_628 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_623

theorem ec91817_1777_1_629 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  ec91817_1777_1_38 (ec91817_1777_1_307 (ec91817_1777_1_199 ec91817_1777_1_489 (ec91817_1777_1_76 ec91817_1777_1_489 ec91817_1777_1_489)))

@[reducible] noncomputable def ec91817_1777_1_630 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec91817_1777_1_192 ec91817_1777_1_619

@[reducible] noncomputable def ec91817_1777_1_631 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_630

@[reducible] noncomputable def ec91817_1777_1_632 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_630 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_633 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_542 ec91817_1777_1_576

@[reducible] noncomputable def ec91817_1777_1_634 :
    Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec91817_1777_1_606 ec91817_1777_1_433

@[reducible] noncomputable def ec91817_1777_1_635 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece ec91817_1777_1_634

@[reducible] noncomputable def ec91817_1777_1_636 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))))) :=
  @ec91817_1777_1_5 (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec91817_1777_1_233 (@OAI.NumberTheory.EffectiveVojta.instNamedProd Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedBool (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec91817_1777_1_610))

@[reducible] noncomputable def ec91817_1777_1_637 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_324 ec91817_1777_1_627

@[reducible] noncomputable def ec91817_1777_1_638 :
    Primcodable.{0} (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) :=
  @Primcodable.prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece) Primcodable.bool ec91817_1777_1_635

@[reducible] noncomputable def ec91817_1777_1_639 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_426 ec91817_1777_1_618

@[reducible] noncomputable def ec91817_1777_1_640 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_12 (show Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))))) from inferInstance) ec91817_1777_1_636

@[reducible] noncomputable def ec91817_1777_1_641 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))) ec91817_1777_1_235 (@ec91817_1777_1_5 (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec91817_1777_1_233 ec91817_1777_1_619)

@[reducible] noncomputable def ec91817_1777_1_642 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_46 ec91817_1777_1_641

@[reducible] noncomputable def ec91817_1777_1_643 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_641 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec91817_1777_1_644 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec91817_1777_1_12 (show Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))))) from inferInstance) ec91817_1777_1_636) ec91817_1777_1_326

@[reducible] noncomputable def ec91817_1777_1_645 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece))) :=
  @ec91817_1777_1_20 (Prod.{0, 0} Bool (List.{0} OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece)) ec91817_1777_1_310 ec91817_1777_1_638

@[reducible] noncomputable def ec91817_1777_1_646 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_435 ec91817_1777_1_633

@[reducible] noncomputable def ec91817_1777_1_647 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ec91817_1777_1_579 ec91817_1777_1_579

@[reducible] noncomputable def ec91817_1777_1_648 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_577 ec91817_1777_1_591

@[reducible] noncomputable def ec91817_1777_1_649 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_0 (show Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) from inferInstance) ec91817_1777_1_647

@[reducible] noncomputable def ec91817_1777_1_650 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_649

@[reducible] noncomputable def ec91817_1777_1_651 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_649

@[reducible] noncomputable def ec91817_1777_1_652 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_588 ec91817_1777_1_582

@[reducible] noncomputable def ec91817_1777_1_653 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_584 ec91817_1777_1_584

@[reducible] noncomputable def ec91817_1777_1_654 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_583 ec91817_1777_1_592

@[reducible] noncomputable def ec91817_1777_1_655 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) ec91817_1777_1_86 ec91817_1777_1_647

@[reducible] noncomputable def ec91817_1777_1_656 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec91817_1777_1_229 ec91817_1777_1_648

/-! ## Results -/

end OAI.NumberTheory.EffectiveVojta
end
end


