-- Prove2me | Definitions.hex_22.hex_f8.Def_OAIQ844VE123
-- name    : OAIQ844VE123
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:31:17.036487+00:00
-- url     : https://prove2.me/theorems/22f8904a-ec4b-5d52-8c5f-6a853ca9b04f
-- title:
--   Definitions bundle OAIQ844VE123 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 71 declarations of OpenAI's Lean: 24 definitions, 1 inductive type or structure, 6 instances and 40 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ModelContact.EncodesTarget`, `OAI.NumberTheory.EffectiveVojta.ModelInput.Piece.Valid`, `OAI.NumberTheory.EffectiveVojta.ModelInput.Piece.compile`, `OAI.NumberTheory.EffectiveVojta.ModelInput.Valid`, `OAI.NumberTheory.EffectiveVojta.ModelInput.compile`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_21`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_48`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_49`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_51`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_54`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_58`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_62`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_65`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_9`, `OAI.NumberTheory.EffectiveVojta.SolverSpecification`, `OAI.NumberTheory.EffectiveVojta.Source.compileContact`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Estimate`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.estimate`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.packing`, `OAI.NumberTheory.Vojta.Comparison.field`, `OAI.NumberTheory.Vojta.Geometry.AlgPoint.desc`, `OAI.NumberTheory.Vojta.Geometry.AlgPoint.field`, `OAI.NumberTheory.Vojta.Geometry.AlgPoint.fromResidue`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_AffinePresentation`, `EffectiveVojta_ModelContactEncoding`, `EffectiveVojta_Obstruction_AsymptoticEstimates`, `EffectiveVojta_Obstruction_ObstructionOfNetworks`, `EffectiveVojta_ProofSearchAlgorithms`, `EffectiveVojta_Transfer_AuxiliaryIntegers`, `EffectiveVojta_Transfer_IntegerJetBound`, `EffectiveVojta_Transfer_JetTransfer`, `EffectiveVojta_Transfer_TupleEncoding`, `Transcendence_Deep_Lisse_Near`, `Transcendence_Eff_Basic`, `Transcendence_Eff_Finite`, `Transcendence_Geo_Resolution_Scene`, `Vojta_Comparison_Counting`, `Vojta_Geometry_AlgebraicPoint_FieldOfDefinition`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE073`, `OAIQ844VE075`, `OAIQ844VE076`, `OAIQ844VE080`, `OAIQ844VE081`, `OAIQ844VE082`, `OAIQ844VE083`, `OAIQ844VE086`, `OAIQ844VE091`, `OAIQ844VE093`, `OAIQ844VE098`, `OAIQ844VE099` and `OAIQ844VE100` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE139`; the proofs of `OAI.NumberTheory.Transcendence.Effective.can_semi_exists_uniform_s844` and `OAI.NumberTheory.Transcendence.Effective.can_semi_test_nat_s844`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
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
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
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
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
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
import Mathlib.RingTheory.LocalRing.Basic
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
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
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
import Definitions.hex_c0.hex_b2.Def_OAIQ844VE073
import Definitions.hex_49.hex_fa.Def_OAIQ844VE075
import Definitions.hex_31.hex_7e.Def_OAIQ844VE076
import Definitions.hex_d5.hex_7a.Def_OAIQ844VE080
import Definitions.hex_9d.hex_e9.Def_OAIQ844VE081
import Definitions.hex_2e.hex_84.Def_OAIQ844VE082
import Definitions.hex_21.hex_3f.Def_OAIQ844VE083
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_07.hex_40.Def_OAIQ844VE091
import Definitions.hex_98.hex_fd.Def_OAIQ844VE093
import Definitions.hex_d7.hex_7c.Def_OAIQ844VE098
import Definitions.hex_6b.hex_7d.Def_OAIQ844VE099
import Definitions.hex_09.hex_e2.Def_OAIQ844VE100

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic computation: logical operations, tuples; recursion tactics

Effectiveness lemmas. Typically don't have to be invoked by name: just use
the `eff` tactic. See Tactic.lean for a guide.

Also adds `eff_destruct`, `eff_rec` for case splitting, recursion;
see below for usage.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Logic -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_ne :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Sort u) fun (α : Sort u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y)))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) Not) OAI.NumberTheory.Transcendence.Effective.eff_not) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Sort u) fun (α : Sort u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) Not) OAI.NumberTheory.Transcendence.Effective.eff_not) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Sort u) fun (α : Sort u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) fun (α : Sort u) (x y : α) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) Not) OAI.NumberTheory.Transcendence.Effective.eff_not) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (h : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y))) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) Not) OAI.NumberTheory.Transcendence.Effective.eff_not) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y)) (@id (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) Not) OAI.NumberTheory.Transcendence.Effective.eff_not) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) Not) OAI.NumberTheory.Transcendence.Effective.eff_not) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (Not (@Eq α x y))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) Not) OAI.NumberTheory.Transcendence.Effective.eff_not) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (Not (@Eq α x y))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) Not) OAI.NumberTheory.Transcendence.Effective.eff_not (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) h))))))

/-! ### Bool -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eff_bool_not : Eff Bool.not := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide p inst))) OAI.NumberTheory.Transcendence.Effective.can_decide) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) OAI.NumberTheory.Transcendence.Effective.can_ne) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE
    (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (x : Bool) ↦ Bool) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) Bool.not) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide p inst))) OAI.NumberTheory.Transcendence.Effective.can_decide) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun
    (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) OAI.NumberTheory.Transcendence.Effective.can_ne) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (x : Bool) ↦ Bool) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) Bool.not) fun (b : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun
    (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide p inst))) OAI.NumberTheory.Transcendence.Effective.can_decide) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) OAI.NumberTheory.Transcendence.Effective.can_ne) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe) OAI.NumberTheory.Transcendence.Effective.EProg.here)))
    (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool b) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (Bool.not b)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool b)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide p inst))) OAI.NumberTheory.Transcendence.Effective.can_decide) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun
    (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) OAI.NumberTheory.Transcendence.Effective.can_ne) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (Bool.not b)) (@OAI.NumberTheory.Transcendence.Effective.Tactic.viaVal (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow
    (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide p inst))) OAI.NumberTheory.Transcendence.Effective.can_decide) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) OAI.NumberTheory.Transcendence.Effective.can_ne) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe) OAI.NumberTheory.Transcendence.Effective.EProg.here))) Bool OAI.NumberTheory.Transcendence.Effective.repBool (Bool.not b) (@Decidable.decide
    (@Ne Bool b Bool.true) (@instDecidableNot (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide p inst))) OAI.NumberTheory.Transcendence.Effective.can_decide) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) OAI.NumberTheory.Transcendence.Effective.can_ne) (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide (@Ne Bool b Bool.true) (@instDecidableNot (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true)))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide p inst))) OAI.NumberTheory.Transcendence.Effective.can_decide) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun
    (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) OAI.NumberTheory.Transcendence.Effective.can_ne) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne Bool b Bool.true)) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide (@Ne Bool b Bool.true) (@instDecidableNot (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true)))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun
    [inst : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Decidable.decide p inst))) OAI.NumberTheory.Transcendence.Effective.can_decide (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@Ne Bool b Bool.true) (@instDecidableNot (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) OAI.NumberTheory.Transcendence.Effective.can_ne) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool
    (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq Bool b Bool.true)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne Bool b Bool.true)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq α x y)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Ne α x y))) OAI.NumberTheory.Transcendence.Effective.can_ne (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) Bool b Bool.true) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE
    (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool b) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Eq Bool b Bool.true)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (b : Bool) ↦ @Eq Bool b Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_coe (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) b) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool b) algorithm))))) (@of_eq_true (@Eq Bool (@Decidable.decide (@Ne Bool b Bool.true) (@instDecidableNot
    (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true))) (Bool.not b)) (@Eq.trans Prop (@Eq Bool (@Decidable.decide (@Ne Bool b Bool.true) (@instDecidableNot (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true))) (Bool.not b)) (@Eq Bool (Bool.not b) (Bool.not b)) True (@congrFun' Bool Prop (@Eq Bool (@Decidable.decide (@Ne Bool b Bool.true) (@instDecidableNot (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true)))) (@Eq Bool (Bool.not b)) (@congrArg Bool (Bool → Prop) (@Decidable.decide (@Ne Bool b Bool.true) (@instDecidableNot (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true))) (Bool.not b) (@Eq Bool) (@Eq.trans Bool (@Decidable.decide (@Ne Bool b Bool.true) (@instDecidableNot (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true))) (@Decidable.decide (@Eq Bool b Bool.false) (instDecidableEqBool b Bool.false)) (Bool.not b) (@Decidable.decide.congr_simp (@Ne Bool b Bool.true) (@Eq Bool b Bool.false) (Bool.not_eq_true b) (@instDecidableNot (@Eq Bool b Bool.true) (instDecidableEqBool b Bool.true)) (instDecidableEqBool b Bool.false)) (@Bool.decide_eq_false b (instDecidableEqBool b Bool.false)))) (Bool.not b)) (@eq_self Bool (Bool.not b)))))))

/-! ### Prod -/

universe z

/-! ### Sigma -/

/-! ### Subtype -/

/-! ### Trivial types -/

/-! ### Function combinators, casts -/

end OAI.NumberTheory.Transcendence.Effective

/-!
# Case splitting

`eff_destruct x with [] [y z]` splits on x in an eff goal (e.g. on a list:
nil or cons). Give one bracketed group of names per constructor in order,
one name per argument (`eff_intro` style).

Leaves goals for prerequisites (typically compute x); then the original
goal in each case, after substituting x. Use distinct names to avoid surprises
when substitution reorders the context. If you want to keep an equation
instead of substitution (or the target to split on is not a variable) use
`eff_destruct h : t with ...`.

With `eff_destruct!`, prerequisites are solved automatically (like `eff`).

This works off case split lemmas, `` lemmas delivering
`splitOnE x A` from prerequisites followed by an arrow input per
branch, wrapped with `eCase` and binding some parameters followed by a
last binder, an equation `x = ...`. See below for examples. Branches
don't *have* to correspond to constructors.
-/
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repLocalization _root_.OAI.NumberTheory.Transcendence.Effective.repModQuot _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom _root_.OAI.NumberTheory.Transcendence.Effective.repSubmodule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effectivity with finite types

`listAll`, `finData`, finite-domain functions, equivalences; bounded
quantification and more semidecision rules.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Finite enumeration -/

/-! ### Quantification -/

/-! ### Semideciding equality -/

/-! ### Equivalences -/

noncomputable instance repEquiv {α : Type u} {β : Type v} [ERep α] [ERep β] :
    ERep (α ≃ β) :=
  .via fun e => (e.toFun, e.invFun)


universe z

/-! ### Equivalence with Fin -/

/-! ### Functions on a finite domain -/

/-! ### Examples -/

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite refinements and products

Refinement lemmas for concrete sites, including working "near" a chart point.
Finite products of sheaves in the concrete model.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}

instance instAdditiveForallPi {d : ∀ i, Sheets (D i)} [∀ i p, AddCommGroup (D i p)] [∀ i, (d i).Additive] :
    (pi d).Additive where
  zero _ i := (d i).good_zero _
  add _ _ _ h g i := (h i).add (g i)
  neg _ _ h i := (h i).neg

end Sheets

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ModelContactEncoding
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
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

namespace ModelContact

variable (m : ModelContact π D)

/-- Equations in the encoding (as used by `ChartAt`). -/
def EncodesTarget (q : Patch m.model) (α : k) (ps : List Poly) : Prop :=
  ∃ B, m.Equations q B ∧ ps.map (Poly.val · α q.n) =
    B.map (MvPolynomial.map (countingBase m.S).val.toRingHom)

end ModelContact

namespace ModelInput

def Piece.Valid (m : ModelContact π D) (a : Patch π) (α : k)
    (q : Patch m.model) (p : Piece) : Prop :=
  p.1.1 = q.n ∧ GraphEqs a (q.pullback m.pb) (𝟙 X) α p.1.2 ∧
    m.EncodesTarget q α p.2

/-- Each piece corresponds to a chart; corresponding charts cover the model. -/
def Valid (m : ModelContact π D) (a : Patch π) (α : k) (i : ModelInput) : Prop :=
  ContactCode.Covers α m.S i.1 ∧
  (∀ p ∈ i.2, ∃ q, Piece.Valid m a α q p) ∧
  (∀ y : m.Y, ∃ p ∈ i.2, ∃ q, Piece.Valid m a α q p ∧ y ∈ q.U)

def Piece.compile (n : ℕ) (p : Piece) : Recipe × List Poly :=
  (Recipe.graph n p.1.1 p.1.2, p.2)

def compile (n : ℕ) (i : ModelInput) : ContactCode :=
  (i.1, false, i.2.map (Piece.compile n))

end ModelInput

end OAI.NumberTheory.EffectiveVojta
end
end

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

namespace Source

-- Large product
set_option synthInstance.maxSize 1000

section Contact

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

def compileContact (n : ℕ) (v : ModelInput ⊕ HomInput) : ContactCode :=
  Sum.casesOn v (ModelInput.compile n) (HomInput.compile n)

attribute [local irreducible] Primrec

end Contact

end Source

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AsymptoticEstimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size estimates at large degree

For fixed parameters and polynomial size bounds, the budget `ζ T H` eventually
dominates the logarithmic size of every marked tensor layout. The sum of the
logarithms of the simulation moduli eventually exceeds the height allowance
for one distinguished probe.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Filter
open Fintype (card)
open Real (exp log)

variable (P : ProbeParameters)

lemma zeta_small : 2 * P.σ.zeta ≤ 1 := by
  rw [Scale.zeta, ← mul_div_assoc, mul_one, div_le_one P.σ.S_pos]
  exact le_trans (by norm_num) P.σ.hS

theorem ec4604_2031_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) c) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec4604_2031_1_37 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat), @LE.le.{0} Nat instLENat m (OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast m) (@Nat.cast.{0} Real Real.instNatCast (ec4604_2031_1_4 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (hm : @LE.le.{0} Nat instLENat m (OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe m (ec4604_2031_1_4 P) hm

theorem ec4604_2031_1_117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_23 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_2031_1_23 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.H_pos P))

theorem ec4604_2031_1_118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec4604_2031_1_107 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_107 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec4604_2031_1_107 P)

theorem ec4604_2031_1_148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LT.lt.{0} Real Real.instLT (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)

theorem ec4604_2031_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_271 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_271 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_21 m) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_271 P T) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_271 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_21 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_271 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_21 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_271 P T)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ (ec4604_2031_1_38 m (ec4604_2031_1_271 P T)).2.2.2.2.2.2

theorem ec4604_2031_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_23 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (ec4604_2031_1_134 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec4604_2031_1_23 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec4604_2031_1_101 T) (ec4604_2031_1_78 P ec4604_2031_1_42) (ec4604_2031_1_134 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec4604_2031_1_23 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (ec4604_2031_1_2 P (ec4604_2031_1_101 T) ec4604_2031_1_42 (ec4604_2031_1_101 T) (ec4604_2031_1_102 T))

theorem ec4604_2031_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_53 (ec4604_2031_1_348 P T)

theorem ec4604_2031_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T) ec4604_2031_1_34 (ec4604_2031_1_348 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_52 (ec4604_2031_1_348 P T)

theorem ec4604_2031_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_51 (ec4604_2031_1_348 P T)

theorem ec4604_2031_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_51 (ec4604_2031_1_367 P T m)

theorem ec4604_2031_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_53 (ec4604_2031_1_367 P T m)

theorem ec4604_2031_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_52 (ec4604_2031_1_367 P T m)

theorem ec4604_2031_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T) ec4604_2031_1_9 (ec4604_2031_1_279 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_57 (ec4604_2031_1_348 P T) ec4604_2031_1_9 (ec4604_2031_1_232 P T) (ec4604_2031_1_279 P T) (ec4604_2031_1_354 P T)

theorem ec4604_2031_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) ec4604_2031_1_9 (ec4604_2031_1_258 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_57 (ec4604_2031_1_367 P T m) ec4604_2031_1_9 (ec4604_2031_1_295 P T m) (ec4604_2031_1_258 P T m) (ec4604_2031_1_372 P T m)

theorem ec4604_2031_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T) ec4604_2031_1_34 (ec4604_2031_1_348 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_354 P T

theorem ec4604_2031_1_761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T) ec4604_2031_1_9 (ec4604_2031_1_279 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_422 P T

theorem ec4604_2031_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_23 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (ec4604_2031_1_134 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_315 P T

theorem ec4604_2031_1_771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_353 P T

theorem ec4604_2031_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_355 P T

theorem ec4604_2031_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_23 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_117 P T

theorem ec4604_2031_1_776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LT.lt.{0} Real Real.instLT (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_103 P) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_103 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_95 P T) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_95 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_148 P T

theorem ec4604_2031_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat), @LE.le.{0} Nat instLENat m (OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast m) (@Nat.cast.{0} Real Real.instNatCast (ec4604_2031_1_4 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (hm : @LE.le.{0} Nat instLENat m (OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec4604_2031_1_37 P m hm

theorem ec4604_2031_1_788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) ec4604_2031_1_9 (ec4604_2031_1_258 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_425 P T m

theorem ec4604_2031_1_789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_369 P T m

theorem ec4604_2031_1_791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_271 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_271 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_21 m) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_271 P T) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_271 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_21 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_271 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) (ec4604_2031_1_271 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_21 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_271 P T)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_290 P T m

theorem ec4604_2031_1_794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_371 P T m

theorem ec4604_2031_1_795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_372 P T m

theorem ec4604_2031_1_796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T)) → @LT.lt.{0} Real Real.instLT (ec4604_2031_1_199 P T) (ec4604_2031_1_792 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec4604_2031_1_792 P T m) (ec4604_2031_1_199 P T) h

lemma pairwise_modulus (T : ℕ) :
    Pairwise (fun i j => IsCoprime (modulus P T i) (modulus P T j)) := by
  intro i j hij
  exact ((Nat.coprime_primes (P.prime_prime _ i.2) (P.prime_prime _ j.2)).mpr
    (P.prime_distinct _ _ i.2 j.2 (Subtype.coe_injective.ne hij))).isCoprime.pow

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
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

@[reducible] noncomputable def ec91635_4282_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) (nat_lit 1)

@[reducible] noncomputable def ec91635_4282_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_9

@[reducible] noncomputable def ec91635_4282_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_21

@[reducible] noncomputable def ec91635_4282_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_36

@[reducible] noncomputable def ec91635_4282_1_48 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) (nat_lit 1) ec91635_4282_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3169126500783440103298247262604093554704))

@[reducible] noncomputable def ec91635_4282_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_45

@[reducible] noncomputable def ec91635_4282_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_49

@[reducible] noncomputable def ec91635_4282_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_51

@[reducible] noncomputable def ec91635_4282_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_54

@[reducible] noncomputable def ec91635_4282_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_58

@[reducible] noncomputable def ec91635_4282_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_62

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProofSearchAlgorithms
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two algorithms from a single proof search

A query carries either a prescribed constant or a request for a positive bound.
The answer gives a cut and a slack bound. The wrappers implement the two output
conventions and share a criterion for correctness and termination.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

set_option synthInstance.maxSize 1000

/-- The specifications in `UniformSolver` and `PrescribedConstantSolver`, for a pair of algorithms. -/
structure SolverSpecification (solve : Input →. Cut × ℤ) (prescribe : Input × ℤ →. Cut) : Prop where
  solve_partrec : Partrec solve
  solve_spec (u) (P : Problem) (α : P.K) :
    P.Encoded α u →
    ∃ e C, (e, C) ∈ solve u ∧ 0 < C ∧ P.Solved α e C
  prescribe_partrec : Partrec prescribe
  prescribe_spec (u) (P : Problem) (α : P.K) :
    P.Encoded α u → 0 < topologicalKrullDim P.X →
    ∀ C : ℤ, ∃ e ∈ prescribe (u, C), P.Solved α e C

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_IntegerJetBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

open OAI.NumberTheory.Transcendence.Arith.Gauge

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

theorem estimate {k : ℕ} (hb : Jacobian.IntegerJacobianEstimate k) : Estimate (exp^[k]) := by
  intro d s n c H D hd hs hdn hsn hn hc hH hlarge hD
    x avoid hx ξ z t hξ hz hj y η hη hy hnumer f hf
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  -- Recover the integers and polynomials.
  choose X hX using fun i : Fin d => (hx i i.isLt).1
  choose Y hY using fun (a : Fin s) (i : Fin d) => (hy a a.isLt i i.isLt).1
  obtain ⟨Z, hdZ, hcZ, hZ, hdifZ⟩ := hj
  choose t' hj' ht' using fun (a : Fin s) (i : Fin d) => hnumer a a.isLt i i.isLt
  choose N hdN hcN hN hdifN using hj'

  -- Change of Jacobian.
  let r := (z ^ 2) ^ d / det d ξ
  have jac (a : Fin s) :
      (eval X (clearedJacobian Z (N a)) : ℚ) =
        r * det d (η a) * ∏ i : Fin d, y a i := by
    rw [cast_eval X hX]
    refine ev_clearedJac hξ hZ (hN a) ?_
    intro i j
    rw [hdifN a i j j.isLt, hdifZ j j.isLt, ht' a i j j.isLt]
  have hy0 (a : Fin s) (i : Fin d) : y a i ≠ 0 := (hy a a.isLt i i.isLt).2.1
  have jac_ne (a : Fin s) : (eval X (clearedJacobian Z (N a)) : ℚ) ≠ 0 := by
    have hr : r ≠ 0 := div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) hξ
    rw [jac]
    exact mul_ne_zero (mul_ne_zero hr (hη a a.isLt))
      (Finset.prod_ne_zero_iff.mpr fun i _ => hy0 a i)

  -- Express the mean as the left side of the integer Jacobian bound.
  choose chart hchart using show ∀ v, ∃ a : Fin s,
      f v = logv v (det d (η a)) - cost d (y a) v from by
    intro v
    obtain ⟨a, ha, e⟩ := hf v
    exact ⟨⟨a, ha⟩, e⟩
  have loc (v : Place ℚ) :
      log (v.abv (eval X (clearedJacobian Z (N (chart v))))) -
        arch v (∑ i, log |(Y (chart v) i : ℝ)|) =
      logv v r + f v := by
    rw [hchart v]
    exact OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.local_identity v (y := fun i : Fin d => y (chart v) i)
      (hY _) (jac_ne _) (jac _)
  have hf' : HasMean f (RealWorld.mean f) :=
    Light.hasMean (show Light ⇑f from f.hasFiniteSupport)
  have hmean := ((hasMean_logv r).add hf').eq
  rw [zero_add, ← _root_.funext loc] at hmean
  rw [← hmean]

  -- Now apply the bound.
  refine hb n c H hn hc hlarge
    (by simpa using hdn) (by simpa using hsn) Z N hdZ hdN
    ?_ ?_ X Y ?_ ?_ ?_ ?_ (fun a => Int.cast_ne_zero.mp (jac_ne a)) ?_ ?_ chart
  · intro m
    rw [← Int.norm_eq_abs]
    exact (norm_coeff_le ..).trans hcZ
  · intro a i m
    rw [← Int.norm_eq_abs]
    exact (norm_coeff_le ..).trans (hcN a i)
  · intro i
    apply abs_le_exp
    rw [hX]
    exact (hx i i.isLt).2
  · intro a i
    apply abs_le_exp
    rw [hY]
    exact (hy a a.isLt i i.isLt).2.2
  · intro a i
    apply (Int.cast_ne_zero (α := ℚ)).mp
    rw [hY]
    exact hy0 a i
  · apply (Int.cast_ne_zero (α := ℚ)).mp
    rwa [cast_eval X hX, hZ]
  · intro a i
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, cast_eval X hX, cast_eval X hX, hN, hZ, hY]
  · intro p hp hd
    exact eval_ne_zero_of_pair avoid X hX hp (Nat.cast_le.mp (hd.trans hD))
      (div_nonneg hH (zero_le_one.trans hc))

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_AuxiliaryIntegers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

/-- Noise at all scales by powers of two. -/
theorem grid :
    ∃ v : Place ℚ, ¬ v.IsInf ∧ ∀ L : ℝ, 0 ≤ L →
      ∃ r : ℚ, Whole r ∧ r ≠ 0 ∧ height r ≤ L ∧ |L + logv v r| ≤ 1 := by
  classical
  obtain ⟨⟨v, hv⟩⟩ := (inferInstance : Nonempty (PPlace ℚ 2))
  have hlog : logv (.fin v) 2 = -log 2 := by
    simpa [hv, step] using logv_prime v v
  have hh : height (2 : ℚ) = log 2 := by
    have := height_intCast ℚ 2
    rw [Int.norm_eq_abs] at this
    norm_num at this
    exact this
  have hpos : 0 < log 2 := log_pos (by norm_num)
  refine ⟨.fin v, Place.not_isInf_fin _, fun L hL => ?_⟩
  let n := ⌊L / log 2⌋₊
  have hn : (n : ℝ) * log 2 ≤ L :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hL hpos.le))
  refine ⟨2 ^ n, ⟨2 ^ n, by simp⟩, by positivity, ?_, ?_⟩
  · rwa [height_pow, hh]
  · rw [logv, map_pow, Real.log_pow, ← logv, hlog, mul_neg, ← sub_eq_add_neg,
      abs_of_nonneg (sub_nonneg.mpr hn)]
    have hlt : L < ((n : ℝ) + 1) * log 2 :=
      (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
    linarith only [hlt, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JetTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

-- Repeat World.Estimate with internal types.
def Estimate (T : M.ty (.real ⟶ₛ .real)) : Prop :=
  ∀ (d s : M.N) (n c H : M.R) (D : M.N),
    0 < d → 0 < s → M.ofNat d ≤ n → M.ofNat s ≤ n →
    10 ≤ n → 1 ≤ c → 0 ≤ H → T (n + c) ≤ H → T n ≤ M.ofNat D →
  ∀ (x : Vec M),
    (∀ y b, Pair d x y (H / c) (D + M.pow (D + 1) d) 0 b → b = 0) →
    (∀ i < d, Whole (x i) ∧ M.height (x i) ≤ H) →
  ∀ (ξ : Mat M) (z : M.Q) (t : Vec M),
    det d ξ ≠ 0 → z ≠ 0 →
    Jet d x ξ n (H / T (n + c)) z t →
  ∀ (y : Mat M) (η : M.ty (.nat ⟶ₛ mat)),
    (∀ a < s, det d (η a) ≠ 0) →
    (∀ a < s, ∀ i < d, Whole (y a i) ∧ y a i ≠ 0 ∧ M.height (y a i) ≤ H) →
    (∀ a < s, ∀ i < d, ∃ t',
      Jet d x ξ n (H / T (n + c)) (z * y a i) t' ∧
      ∀ j < d, t' j = z * (y a i * η a j i) + y a i * t j) →
  ∀ (f : M.Cost .rat),
    (∀ v, ∃ a, a < s ∧ f v = M.logAbs (det d (η a)) v - cost d (y a) v) →
    M.mean f ≤ H / n

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def estimate (hg : Jacobian.IntegerJacobianBound) :
    Event (fun M : ManySortedModel C => Estimate (T M)) := by
  exact (ec85159_2877_1_404 C fun (c : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.estimate (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec85159_2877_1_2 (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ ec85159_2877_1_51))))))))) (ec85159_2877_1_2 ec85159_2877_1_51)) fun {I A : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Nonempty I] [inst_3 : Fintype A] [inst_4 : Nonempty A] ↦ @hg I A inst inst_1 inst_2 inst_3 inst_4)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_TupleEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def packing (A : Fam C) : ManySortedModel.Event (fun M => Packing M A) := by
  exact (by rename_i ec_h0; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mono C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (d : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) {n : Nat} (f : Fin n → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (i : Fin n), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pack C M A d n f) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@Fin.val n i))) (f i)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pack_apply C A) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (hp : ∀ (d : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) {n : Nat} (f : Fin n → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (i : Fin n), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pack C M A d n f) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@Fin.val n i))) (f i)) ↦
  @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing.mk C M A fun {I : Type} {d : Nat} (e : Equiv I (Fin d)) (f : I → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) ↦
    let x := @OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M A (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 370129009567861742950073399) (instOfNatNat (nat_lit 370129009567861742950073399)))) fun (c : C) ↦ @Classical.choice (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.nonempty C A c);
    @Exists.intro (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A)) (fun (g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A)) ↦ ∀ (i : I), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A g (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.idx C M I d e i)) (f i)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pack C M A x d fun (j : Fin d) ↦ f (@DFunLike.coe (Equiv (Fin d) I) (Fin d) (fun (x : Fin d) ↦ I) (@EquivLike.toFunLike (Equiv (Fin d) I) (Fin d) I (@Equiv.instEquivLike (Fin d) I)) (@Equiv.symm I (Fin d) e) j)) fun (i : I) ↦ (by (try delta OAI.NumberTheory.EffectiveVojta.Transfer.Rational.idx); exact (@Eq.mp (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pack C M A x d fun (j : Fin d) ↦ f (@DFunLike.coe (Equiv (Fin d) I) (Fin d) (fun (x : Fin d) ↦ I) (@EquivLike.toFunLike (Equiv (Fin d) I) (Fin d) I (@Equiv.instEquivLike (Fin d) I)) (@Equiv.symm I (Fin d) e) j)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@Fin.val d (@DFunLike.coe (Equiv I (Fin d)) I (fun (x : I) ↦ Fin d) (@EquivLike.toFunLike (Equiv I (Fin d)) I (Fin d) (@Equiv.instEquivLike I (Fin d))) e i)))) (f (@DFunLike.coe (Equiv (Fin d) I) (Fin d) (fun (x : Fin d) ↦ I) (@EquivLike.toFunLike (Equiv (Fin d) I) (Fin d) I (@Equiv.instEquivLike (Fin d) I)) (@Equiv.symm I (Fin d) e) (@DFunLike.coe (Equiv I (Fin d)) I (fun (x : I) ↦ Fin d) (@EquivLike.toFunLike (Equiv I (Fin d)) I (Fin d) (@Equiv.instEquivLike I (Fin d))) e i)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pack C M A x d fun (j : Fin d) ↦ f (@DFunLike.coe (Equiv (Fin d) I) (Fin d) (fun (x : Fin d) ↦ I) (@EquivLike.toFunLike (Equiv (Fin d) I) (Fin d) I (@Equiv.instEquivLike (Fin d) I)) (@Equiv.symm I (Fin d) e) j)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@Fin.val d (@DFunLike.coe (Equiv I (Fin d)) I (fun (x : I) ↦ Fin d) (@EquivLike.toFunLike (Equiv I (Fin d)) I (Fin d) (@Equiv.instEquivLike I (Fin d))) e i)))) (f i)) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) Prop (f (@DFunLike.coe (Equiv (Fin d) I) (Fin d) (fun (x : Fin d) ↦ I) (@EquivLike.toFunLike (Equiv (Fin d) I) (Fin d) I (@Equiv.instEquivLike (Fin d) I)) (@Equiv.symm I (Fin d) e) (@DFunLike.coe (Equiv I (Fin d)) I (fun (x : I) ↦ Fin d) (@EquivLike.toFunLike (Equiv I (Fin d)) I (Fin d) (@Equiv.instEquivLike I (Fin d))) e i))) (f i) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pack C M A x d fun (j : Fin d) ↦ f (@DFunLike.coe (Equiv (Fin d) I) (Fin d) (fun (x : Fin d) ↦ I) (@EquivLike.toFunLike (Equiv (Fin d) I) (Fin d) I (@Equiv.instEquivLike (Fin d) I)) (@Equiv.symm I (Fin d) e) j)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@Fin.val d (@DFunLike.coe (Equiv I (Fin d)) I (fun (x : I) ↦ Fin d) (@EquivLike.toFunLike (Equiv I (Fin d)) I (Fin d) (@Equiv.instEquivLike I (Fin d))) e i))))) (@congrArg I (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@DFunLike.coe (Equiv (Fin d) I) (Fin d) (fun (x : Fin d) ↦ I) (@EquivLike.toFunLike (Equiv (Fin d) I) (Fin d) I (@Equiv.instEquivLike (Fin d) I)) (@Equiv.symm I (Fin d) e) (@DFunLike.coe (Equiv I (Fin d)) I (fun (x : I) ↦ Fin d) (@EquivLike.toFunLike (Equiv I (Fin d)) I (Fin d) (@Equiv.instEquivLike I (Fin d))) e i)) i f (@Equiv.symm_apply_apply I (Fin d) e i))) (@hp x d (fun (j : Fin d) ↦ f (@DFunLike.coe (Equiv (Fin d) I) (Fin d) (fun (x : Fin d) ↦ I) (@EquivLike.toFunLike (Equiv (Fin d) I) (Fin d) I (@Equiv.instEquivLike (Fin d) I)) (@Equiv.symm I (Fin d) e) j)) (@DFunLike.coe (Equiv I (Fin d)) I (fun (x : I) ↦ Fin d) (@EquivLike.toFunLike (Equiv I (Fin d)) I (Fin d) (@Equiv.instEquivLike I (Fin d))) e i))))))

variable [M.Basic]

variable {M} [Packing M .rat] [Packing M vec] [DetLaws M]

open Function

theorem det_bundle [Fintype I] [DecidableEq I] (A : I → I → M.Q) :
    det d (bundle e fun i => bundle e (A i)) = (Matrix.of A).det := by
  let D := fun B : I → I → M.Q => det d (bundle e fun i => bundle e (B i))
  have lin [DecidableEq I] (B : I → I → M.Q) (i : I) (x y : I → M.Q) (r s : M.Q) :
      D (update B i (r • x + s • y)) = r * D (update B i x) + s * D (update B i y) := by
    refine DetLaws.lin _ _ _ _ _ _ _ (idx_lt M e i) ?_ ?_
    · refine all_idx M e (fun k h => all_idx M e (fun j => ?_))
      have hk : k ≠ i := ne_of_apply_ne _ h
      simp [bundle_apply, hk]
    · refine all_idx M e (fun j => ?_)
      simp [bundle_apply]

  let alt : (I → M.Q) [⋀^I]→ₗ[M.Q] M.Q :=
    { toFun := D
      map_update_add' := by
        intro _ B i x y; simpa using lin B i x y 1 1
      map_update_smul' := by
        intro _ B i r x; simpa using lin B i x x r 0
      map_eq_zero_of_eq' := by
        intro B i k he h
        refine DetLaws.alt _ _ _ _ (idx_lt M e i) (idx_lt M e k)
          ((idx_inj M e).ne h) (all_idx M e (fun j => ?_))
        simp [bundle_apply, he] }
  have unit : alt (Pi.basisFun M.Q I) = 1 := by
    refine DetLaws.unit _ _ (all_idx M e (fun i => ?_))
      (all_idx M e (fun i => all_idx M e (fun j h => ?_)))
    · simp [bundle_apply]
    · have : i ≠ j := ne_of_apply_ne _ h
      simp [bundle_apply, this.symm]
  change alt A = _
  rw [alt.eq_smul_basis_det (Pi.basisFun M.Q I), unit, one_smul, Pi.basisFun_det]
  rfl

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Scene
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scenes and steps

A scene is a smooth qc scheme over the ground field
equipped with a border, given by wall ideal sheaves.
A step between scenes is a blowup with a center suited
to the border, appending a new label.
It induces moves between places and preserves dimension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {A : Finset ℕ} {C : X.X.IdealSheafData}

namespace Step

variable (s : Step X Y)

instance instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove (y : Y.X) : IsLocalHom (s.move y).φ :=
  inferInstanceAs (IsLocalHom (s.f.mapOs y))

end Step

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_AlgebraicPoint_FieldOfDefinition
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic points in the headline statements

We use actual scheme-theoretic points with values in an algebraic
closure (or other extension), and the actual intermediate field of
definition, the image of the residue field.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

namespace AlgPoint

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable (x : AlgPoint π Ω)

/-- Field of definition K(x). -/
def field : IntermediateField K Ω where
  carrier := x.val.evalField
  mul_mem' := mul_mem
  add_mem' := add_mem
  inv_mem' := fun _ => inv_mem
  algebraMap_mem' r := by
    apply Scheme.pt.evalField_pt_le π x.val
    rw [x.liesOver, Scheme.pt.evalField_eq_sp, Sp.toRingHom_pt]
    exact Subfield.subset_closure ⟨r, rfl⟩

lemma defined_iff (E : IntermediateField K Ω) :
    (∃ y : X.pt E, y.map E.val.toRingHom = x.val) ↔ x.field ≤ E := by
  have he : Set.range E.val.toRingHom = E := Subtype.range_coe
  rw [Scheme.pt.exists_map_field_iff, he, ← x.val.coe_evalField]
  rfl

def fromResidue : X.residueField x.support →+* x.field :=
  x.val.evalRes.codRestrict x.field (fun r => ⟨r, rfl⟩)

lemma fromResidue_surjective : Function.Surjective x.fromResidue := by
  rintro ⟨_, r, rfl⟩
  exact ⟨r, rfl⟩

/-- The point over its field of definition. -/
def desc : X.pt x.field := (X.ptRes x.support).map x.fromResidue

lemma map_desc : x.desc.map x.field.val.toRingHom = x.val := by
  rw [desc, Scheme.pt.map_map]
  exact x.val.ptRes_map_evalRes

lemma desc_over : x.desc.hom ≫ π = Sp.map (algebraMap K x.field) := by
  have : π.pt x.desc = Sp.pt (algebraMap K x.field) := by
    apply Scheme.pt.map_field_injective x.field.val.toRingHom
    dsimp only
    rw [← Scheme.pt.pt_map, x.map_desc, x.liesOver, Sp.pt_map]
    rfl
  exact congrArg Scheme.pt.hom this

instance instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc : IsPreimmersion x.desc.hom := by
  have : IsClosedImmersion (Sp.map x.fromResidue) :=
    IsClosedImmersion.spec_of_surjective _ x.fromResidue_surjective
  rw [desc, Scheme.pt.hom_map]
  infer_instance

variable [Algebra.IsAlgebraic K Ω] [IsSeparated π] [LocallyOfFiniteType π]

instance instFiniteSubtypeMemIntermediateFieldField : Module.Finite K x.field := by
  have hi : IsIntegralHom (x.desc.hom ≫ π) := by
    rw [x.desc_over]
    apply IsIntegralHom.SpecMap_iff.mpr
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hi' := IsIntegralHom.of_comp x.desc.hom π
  have hcl : IsClosedImmersion x.desc.hom :=
    .of_isPreimmersion _ x.desc.hom.isClosedMap.isClosed_range
  have h : IsFinite (x.desc.hom ≫ π) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨hi, inferInstance⟩
  rw [x.desc_over] at h
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp h)

instance instNumberFieldSubtypeMemIntermediateFieldField [NumberField K] : NumberField x.field :=
  NumberField.of_module_finite K _

end AlgPoint
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_Counting
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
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

variable [NumberField k]

def field [IsProper π] (x : AlgPt π) : FieldOfDefinition x where
  F := (points x).field
  num := inferInstance
  finite := inferInstance
  desc := ⟨(points x).desc.hom, (points x).desc_over⟩
  extends_eq := congrArg Scheme.pt.hom (points x).map_desc
  minimal E y h := ((points x).defined_iff E).mp ⟨schemePoint y, Scheme.pt.ext h⟩

end OAI.NumberTheory.Vojta.Comparison
end
end
end


