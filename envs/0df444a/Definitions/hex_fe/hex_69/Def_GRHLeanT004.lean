-- Prove2me | Definitions.hex_fe.hex_69.Def_GRHLeanT004
-- name    : GRHLeanT004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-27T13:58:42.287676+00:00
-- url     : https://prove2.me/theorems/fe697ee0-ca7c-4f50-81f9-19bd9a76ffc7
-- title:
--   Definitions bundle GRHLeanT004 — the constant ℓ_d = chowlaSelbergConst d and library material (GRHLean, level 2b)
-- statement:
--   A definitions bundle of the second top-down cut (level 2b) of the compact Lean proof of GRH for Dirichlet $L$-functions ([lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src) at commit 72fead1, folder `grh-compact/src`; Anthropic, Apache-2.0; the proof is Levent Alpöge's, with Claude), in its port to Lean 4.33.1 and Mathlib 0df444a3 with every declaration under the namespace `GRHLean`. It imports `Def_GRHLeanT001`.
--
--   **What the level-2b statements use.** `chowlaSelbergConst d` $= \gamma - \operatorname{Re}\,(\tilde L'/\tilde L)(1)$, with $\gamma$ the Euler–Mascheroni constant and $\tilde L$ = `entireL (quadTwist 1 d)` (bundle `Def_GRHLeanT001`): the Dirichlet $L$-function of the quadratic character modulo $d$, or, when that character is trivial ($d = 2$), Mathlib's entire continuation of $(s-1)L(s, \chi_0)$; the logarithmic derivative is Mathlib's `logDeriv` ($0$ where the function vanishes). It enters the main term of the remainder in (⋆) (`Data.mainAsk`, bundle `Def_GRHLeanT007`).
--
--   **Also carried along.** Library declarations that the carved modules declare and the instances of the later bundles can see, none of which enters the level-2b statements: measure-theoretic and topological structure on matrices and units; sign matrices, inclusion matrices and block matrices (`blockDiagonalAlgHom`, `blockHom`, `IsIntMatrix`, `IsHermUnit`, `Matrix.IsAccretive`, `IsStarStable`); determinantal polynomials; simple complex functions; class functions, means and group-algebra elements on finite groups (`IsClassFunction`, `classInner`, `finMean`); finite fields, labels and Frobenius powers (`IsLabel`, `frobPow`); adic completions (`adicMap`, `compUpTo`); Heisenberg data (`Heisenberg`, `Heisenberg.Rep`, `Heisenberg.MultiplierAction`, `realHeis`, the Gaussian `realVac`); finite-dimensional complex spaces (`FinComplexSpace`); fibre products of schemes (`fibreProd`); `Shape`, `glOp`, `trivialHecke` $\prod_{l<m}(1 - q^lX)$; and the lemmas they rest on.
--
--   The declarations are the source's, carved mechanically: the carve reorders them and restates the namespaces and `open`s each needs. The source's project options `maxHeartbeats 4000000` and `maxSynthPendingDepth 3` are stated as `set_option` lines.
--
--   **Contents.** 123 declarations: 38 definitions or abbreviations, 5 structures, 3 classes, 33 instances and 44 lemmas.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit 72fead1, folder grh-compact/src; Apache-2.0); ported to Lean 4.33.1 and Mathlib 0df444a3 and every declaration moved under the namespace GRHLean. The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf); https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/General/NumberTheory/QuadField.lean, chowlaSelbergConst and library definitions and instances the carve carries along

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Group.Ideal
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.Torsor.Defs
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Multifunctor
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Subfunctor.Equalizer
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Control.Traversable.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.HasLaw
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Rify
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_22.hex_43.Def_GRHLeanT001

section
-- module Solutions.GRHLean.Lib.General.Analysis.OstrowskiTaussky
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Elementary lower bound n ≤ φ(n)(2 log n + 1) for Euler's totient. Schur polynomials in
polynomial coefficients; bialternant formula with the Vandermonde determinant. Tube lemma for a
jointly continuous map over a compact set. Strong integral of a family of bounded operators; small
calculus helpers. Ostrowski-Taussky determinant inequality; operator norm versus matrix entries. -/

open _root_.GRHLean.Finset _root_.Finset _root_.Real _root_.Nat _root_.Finset.Nat _root_.Prime _root_.Nat.Prime _root_.GRHLean.Matrix _root_.Matrix _root_.Polynomial _root_.Real.Polynomial _root_.Fin _root_.Matrix.Fin _root_.Lagrange _root_.MeasureTheory _root_.Function

variable {a} (l : Fin a → ℕ) {R S : Type} [CommRing R] [CommRing S] (r : Fin a → R)
  (s : Multiset R)

variable {Y X Z : Type*} [MeasurableSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] (μ : Measure Y) (F : Y → X →L[ℂ] Z)

/-- For a monoid homomorphism ρ from G to the bounded operators on X, ρ(g)(ρ(h)v) = ρ(gh)v. -/
lemma rep_apply_apply {G} [Monoid G] (ρ : G →* X →L[ℂ] X) g h v : ρ g (ρ h v) =
  ρ (g * h) v := by simp

open _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.Fintype

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.AdeleTopology
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Topology of completions and finite adeles: local compactness, density of field,
conjugation. -/

open _root_.Nat _root_.Set _root_.Fact _root_.IsIntegralClosure _root_.IsLocalRing _root_.NumberField _root_.RestrictedProduct _root_.Valued _root_.GRHLean.WithZero _root_.WithZero
  _root_.WithZeroTopology _root_.IsDedekindDomain.HeightOneSpectrum _root_.Valued.integer

attribute [-simp] multiplicity_eq_one_of_not_finiteMultiplicity

variable {E : Type*}
  [Field E]
  [NumberField E]
  {a : 𝓞 E}

instance (priority := low) instCountable_solutions : Countable E := (integralBasis E).1.injective.countable

attribute [local instance] IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  IsTopologicalAddGroup.rightUniformSpace isUniformAddGroup_of_addCommGroup

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Groups.ValuationPair
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of group theory (textbook or folklore).

This file: Unitary group of a form over a star ring; integral, congruence subgroups; topology
instances. Abstract Heisenberg bicharacter, representation, vacuum function and group action with
cocycle. Twisted norm and its basic laws, tame cyclic actions, profinite rings. Ring pairs behaving
as valuation rings after patching along idempotents. -/

noncomputable section

attribute [-simp] Unitary.mul_star_self_of_mem

attribute [fun_prop] Continuous.mul_const

open _root_.Function _root_.GRHLean.Matrix _root_.Matrix _root_.MeasureTheory _root_.MulOpposite _root_.Set _root_.Set.Notation _root_.Topology _root_.Units

attribute [simp] Matrix.one_apply conjTranspose_fromCols_eq_fromRows_conjTranspose
  conjTranspose_fromRows_eq_fromCols_conjTranspose fromCols_mul_fromRows fromCols_mul_fromBlocks
  fromBlocks_mul_fromRows fromCols_map fromRows_map fromBlocks_multiply fromBlocks_conjTranspose
  fromBlocks_map

/-- Matrices entry by entry: equations, products, products with vectors. -/
lemma entrywise.{u} {R} {m : Type u} : (∀ {n : Type u} {A B : Matrix m n R}, A = B ↔
    ∀ i j, A i j = B i j) ∧ ∀ [Fintype m] [Semiring R], (∀ v w : m → R, v ⬝ᵥ w = ∑ i, v i * w i) ∧
    ∀ {l : Type u} (A : Matrix l m R) i, (∀ v, (A *ᵥ v) i = ∑ j, A i j * v j) ∧
    ∀ {n : Type u} (B : Matrix m n R) k, (A * B) i k = ∑ j, A i j * B j k := by bound

variable {X Y} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

variable {E} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
  [IsFiniteMeasureOnCompacts ν] {f : X → E}

variable {m n R S : Type*}

section

variable [Countable m] [Countable n] [Monoid R] [TopologicalSpace R] [ContinuousMul R]
  [MeasurableSpace R] [BorelSpace R]

instance instMeasurableSpaceMatrix_solutions : MeasurableSpace (Matrix m n R) := .pi

section
variable [SecondCountableTopology R] [Finite m] [Finite n] [Countable R] [LocallyCompactSpace R]
instance instCountableMatrixOfFinite_solutions : Countable (Matrix m n R) :=
  inferInstanceAs (Countable (m → n → R))
instance instLocallyCompactSpaceMatrixOfFinite_solutions : LocallyCompactSpace (Matrix m n R) :=
  inferInstanceAs (LocallyCompactSpace (m → n → R))
instance instBorelSpaceMatrixOfCountableOfSecondCountableTopology_solutions :
    BorelSpace (Matrix m n R) := inferInstanceAs (BorelSpace (m → n → R))
end

variable [PolishSpace R]

instance instPolishSpaceUnits_solutions : PolishSpace Rˣ := have : PolishSpace Rᵐᵒᵖ := opEquiv.symm.polishSpace_induced
  isClosedEmbedding_embedProduct.polishSpace

instance instPolishSpaceMatrixOfCountable_solutions :
    PolishSpace (Matrix m n R) := inferInstanceAs (PolishSpace (m → n → R))

instance instBorelSpaceUnits_solutions : BorelSpace Rˣ := by
  borelize Rˣ; use (continuous_val.measurableEmbedding val_injective).comap_eq

end

instance instMeasureSpaceMatrixOfFintype_solutions [Fintype m] [Fintype n] [MeasureSpace R] : MeasureSpace (Matrix m n R) := .pi

/-- For a map u: m → n of index sets, the n×m matrix whose j-th column is the standard basis
vector e_{u(j)}. -/
def inclMatrix R [Zero R] [One R] (u : m → n) := (1 : Matrix n n R).submatrix id u

/-- The complex diagonal matrix whose diagonal entries are the signs s_i = ±1. -/
def signMatrix (s : n → ℤˣ) := diagonal (s · : n → ℂ)

@[simp] lemma signMatrix_one : @signMatrix n 1 = 1 := by simp [signMatrix]

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R} (ε : n → ℤˣ)

lemma signMatrix_mul_self : signMatrix ε * signMatrix ε = 1 := by simp [signMatrix, ← Int.cast_mul]

variable {f : O →+* S}

variable [StarRing R] [StarRing S] (J : Matrix n n R) (f : R →+* S)

variable {J}
  (hf : ∀ x, f (star x) = star (f x) := by simp)

variable [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] (J : Matrix n n R)

variable {J} [T2Space R]

variable {A} [Fintype m] [AddGroup A] [TopologicalSpace A] [MeasureSpace A]
  [(@volume A _).IsAddHaarMeasure] [SigmaFinite (@volume A _)] [MeasurableAdd A]

instance instSigmaFiniteMatrixVolume_solutions : SigmaFinite (@volume (Matrix m n A) _) := Measure.pi.sigmaFinite _

instance isAddHaarMeasure_pi : (@volume (n → A) _).IsAddHaarMeasure where

instance instIsAddHaarMeasureMatrixVolume_solutions : (@volume (Matrix m n A) _).IsAddHaarMeasure := isAddHaarMeasure_pi

open _root_.ComplexConjugate
variable (W) [AddCommGroup W] [TopologicalSpace W]

/-- A continuous function β on W × W, W a topological abelian group, with values of modulus one,
multiplicative in each variable, and β(x,x) = 1. -/
structure Heisenberg where
  β : W → W → ℂ
  add_left x x' y : β (x + x') y = β x y * β x' y
  add_right x y y' : β x (y + y') = β x y * β x y'
  self_eq_one x : β x x = 1
  norm_eq_one x y : ‖β x y‖ = 1
  cont : Continuous fun p : W × W ↦ β p.1 p.2

namespace Heisenberg

variable {W} [MeasurableSpace W] (H) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

/-- A family of linear isometries ρ(x), x in W, of a complex normed space, strongly continuous,
with ρ(0) = 1 and ρ(x)ρ(y) = β(x,y)ρ(x+y). -/
structure Rep X [NormedAddCommGroup X] [NormedSpace ℂ X] where
  ρ : W → X →L[ℂ] X
  mul x y v : ρ x (ρ y v) = β H x y • ρ (x + y) v
  norm_map x v : ‖ρ x v‖ = ‖v‖
  cont : Continuous fun p : W × X ↦ ρ p.1 p.2

/-- The action of G on W preserves β and μ, and a continuous multiplier Δ: G → ℂ has Δ(1) = 1,
Δ(g⁻¹) = conj Δ(g), Δ(g)Δ(h)Δ((gh)⁻¹) ∬ e(hx)e(ghy)β(x,y)e(x+y) = c(g,h). -/
structure MultiplierAction G [Group G] [TopologicalSpace G] [DistribMulAction G W] (c : G →
  G → ℂ := 1) where
  beta_smul (g : G) (x y : W) : β H (g • x) (g • y) = β H x y
  measurePreserving (g : G) : MeasurePreserving (g • ·) μ μ
  Δ : G → ℂ
  continuous_delta : Continuous Δ
  Δ_one : Δ 1 = 1
  Δ_inv g : Δ g⁻¹ = conj (Δ g)
  cocycle g h : Δ g * Δ h * Δ (g * h)⁻¹ *
    ∫ x, ∫ y, e (h • x) * e ((g * h) • y) * β H x y * e (x + y) ∂μ ∂μ = c g h

end Heisenberg

attribute [local simp] add_mul mul_add smul_smul mul_sub sub_mul

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.AdditiveCharDefs
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
(known result; see Lib.Adelic.Adeles.OneSidedPoisson).

This file: Standard additive character of the adeles; normalised Haar measures; topological
instances. -/

noncomputable section

open _root_.NumberField _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.FourierTransform _root_.Algebra _root_.AddChar _root_.QuotientAddGroup


variable (E) [Field E] [NumberField E]

lemma fourierChar_eq_one {t} : 𝐞 t = 1 ↔ ∃ n : ℤ, t = n := Circle.exp_eq_one.trans (by field_simp)

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.GaloisRep.Hilbert90.TameDescent
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Hilbert 90 for GL_n and norm surjectivity on units, for a cyclic action at
congruence level. The results are stated over Artinian, finite or profinite rings, and also for
finite ideles. The action need only be free away from an invariant element m and have an element of
trace one modulo m, and the cocycles, coboundaries and units are congruent to 1 modulo m. Source: A.
Speiser 1919; J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison,
A. Rosenberg, Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the
norm on O[γ], P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013,
Lemma 2.2. -/

open _root_.Algebra _root_.Nat _root_.Quotient _root_.Filter _root_.GRHLean.Finset _root_.Finset _root_.Function _root_.Ideal _root_.GRHLean.Matrix _root_.Matrix _root_.MulEquiv _root_.GRHLean.Subgroup _root_.Subgroup _root_.Ideal.Quotient

attribute [local simp] map_smul' RingHom.ext_iff add_assoc mul_assoc

variable {R n B V}
  [CommRing R]
  [CommRing B]
  [Fintype n]
  {σ : R →+* R}
  {p : ℕ}
  {m x : R}
  {θ : B →+* B}
  [AddCommGroup V]
  [Module R V]
  (τ : V →ₛₗ[σ] V)

@[to_additive fixed_sum] lemma isFixedPt_prod_range {M} [CommMonoid M] (τ : M →* M) (a : ℕ → M)
  (hp : a p = a 0) (ha : ∀ i, a (i + 1) = τ (a i) := by simp [↓iterate_succ']) : τ ((range p).prod
  a) = (range p).prod a := by cases p with simp_all [↓map_prod, prod_range_add, prod_range_succ' a]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.IdeleHilbert90
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: base change, discreteness and compact quotient, and the modulus for the adeles of
a number field. Base change is proved for finite adeles only, and the full adeles are those of
totally complex fields with chosen embeddings. The measure is normalised so that the field has
covolume one. Source: J. W. S. Cassels, Global Fields, in Cassels-Fröhlich, Algebraic Number Theory,
1967, ch. II §§14-16; A. Weil, Basic Number Theory, ch. IV.

This file: A minor of a generic matrix is a non-zero polynomial. Gauss q-binomial theorem as a sum
over subspaces of a finite vector space. Functoriality of places and finite adeles under field maps
and complex conjugation. Base change of finite adeles as topological modules; Galois invariants of
finite adeles. Hilbert 90 for finite ideles under a cyclic Galois action. -/

open _root_.Algebra _root_.Ideal _root_.GRHLean.Finset _root_.Finset Fint _root_.IsTopologicalAddGroup _root_.Module _root_.NumberField _root_.Submodule _root_.NumberField.mixedEmbedding
  _root_.NumberField.mixedEmbedding.fundamentalCone

variable {K L M}
  [Field K]
  [NumberField K]
  [Field L]
  [Field M]
  [NumberField M]
  (g :
  L →+* M)
  (f : K →+* L)
  {Φ l n n'}
  [Fintype l]
  (τ : Φ)
  (i : l → n')
  (j : l → n)

/-- The minor det(x_{τ,i(a),j(b)})_{a,b∈l} of the variable matrix at τ, in rows i and columns j. -/
noncomputable def letterMinor := (Matrix.of fun a b ↦ @MvPolynomial.X ℂ _ _ (τ, i a, j b)).det

@[simp↓] lemma letterMinor_ne_zero (hi : i.Injective) (hc : j.Injective) : letterMinor τ i j ≠
  0 := by simpa [Matrix.det_apply, letterMinor] using (MvPolynomial.rename_injective (τ, ·.map i j)
  (by aesop_cat)).ne (Matrix.det_mvPolynomialX_ne_zero l ℂ)

/-- For natural numbers q, m and a complex number X, the product of 1 − q^l·X over 0 ≤ l < m. -/
@[simp] noncomputable abbrev trivialHecke (q m : ℕ) (X : ℂ) := ∏ l ∈ range m, (1 - q ^ l * X)

attribute [local instance] IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  rightUniformSpace isUniformAddGroup_of_addCommGroup

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Cohomology.Etale.Defs
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Cohomology as Ext of presheaves: equivalences, dense subfunctors, comparisons, fibre
powers, additivity. -/

noncomputable section

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHLean.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.AddCommGrpCat _root_.AddMonoidHom _root_.Function _root_.CategoryTheory.Abelian _root_.CategoryTheory.Abelian.Ext _root_.FreeAbelianGroup



variable (C) {C'} [Category.{0,1} C] [Category.{0,1} C'] {D T : Type*} [Category* D] [Category* T]

/-- A functor is applied to an object. -/
instance instCoeFunFunctorForall_solutions : CoeFun (D ⥤ T) fun _ ↦ D → T := ⟨obj⟩

/-- A map of functors is applied to an object. -/
instance instCoeFunHomFunctorForallObj_solutions {F G : D ⥤ T} : CoeFun (F ⟶ G) fun _ ↦ ∀ A, F A ⟶ G A := ⟨(·.app)⟩

/-- A subfunctor is applied to an object. -/
instance instCoeFunSubfunctorForallSetObj_solutions {F : D ⥤ _} : CoeFun (Subfunctor F) fun _ ↦ ∀ A, Set (F A) := ⟨(·.obj)⟩

variable {C} {Y E : D ⥤ Type 1} (p : E ⟶ Y) {J : Type 1} (X : J → C ⥤ Type 1)

variable {Y E W : C ⥤ Type 1}
  (ι : C ⥤ CommRingCat.{0})
  (R)
  [Ring R]
  (n : ℕ)
  (U : Subfunctor Y)
  (φ : C' ⥤ C)
  (u : W ⟶ Y)
  (p : E ⟶ Y)

/-- For u: W → Y and p: E → Y, the fibre product W ×_Y E: pairs in W(A) × E(A) with the same
image in Y(A). -/
def fibreProd := mk ({x // u.app · x.1 = p _ x.2})
  fun f ↦ ↾fun x ↦ ⟨(W.map f x.1.1, E.map f x.1.2), by aesop⟩

/-- The second projection W ×_Y E → E from the fibre product of u: W → Y and p: E → Y. -/
def fibreProd.snd : fibreProd u p ⟶ E where app _ := ↾(·.1.2)

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Analysis.ZpowSum
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas (textbook or folklore) of algebraic number theory, commutative algebra and
analysis.

This file: General facts on differents, root discriminants; ramified ideals divide the different.
One-dimensional Sobolev trace inequality, iterated at a cube corner for families. -/

open _root_.Ideal _root_.Set _root_.ENNReal _root_.Fintype _root_.Function _root_.MeasureTheory _root_.Module _root_.NumberField _root_.MeasureTheory.Measure

open scoped _root_.Algebra _root_.Polynomial

variable (K) {L} [Field K] [Field L] [NumberField K] [NumberField L] [IsTotallyComplex K] {x : 𝓞 L}

lemma zpow_sum_of_ne_zero {ι K} [Field K] {s : K} (hs : s ≠ 0) t (f : ι → ℤ) :
    s ^ ∑ i ∈ t, f i = t.prod (s ^ f ·) := t.induction (by simp) (by simp_all [zpow_add₀])

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Covers by sums of representables; Ext commutes with products of coefficient functors. A
pointwise bijection of functors induces isomorphisms on cohomology. Bijectivity criteria for
comparison maps: representables, Čech descent, fibrewise and universal points. -/

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian.Ext _root_.Function _root_.AddCommGrpCat _root_.CategoryTheory.Limits
  _root_.GRHLean.fibreProd _root_.Fin
variable {C}
  [Category C]
  {N I}

variable {C : _} [Category C] {Y E W V : C ⥤ Type 1} {p : E ⟶ Y} {u : W ⟶ Y} {q : V ⟶ W} {v}

@[local simp] lemma isPullback_iff : IsPullback v q p u ↔ (∀ B z, p B (v B z) = u B
    (q B z)) ∧ ∀ B w x, p B x = u B w → ∃! z, q B z = w ∧ v B z = x := by
  simp [IsPullback.iff_app, Types.isPullback_iff, ConcreteCategory.hom_ext_iff, ExistsUnique]; grind

open _root_.CategoryTheory.Abelian _root_.Functor _root_.GRHLean.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.Abelian.Ext _root_.CategoryTheory.ConcreteCategory _root_.CategoryTheory.Arrow _root_.CategoryTheory.Iso

namespace Comparison

attribute [instance] subsingleton_of_projective

end Comparison

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.isAddHaarMeasure_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean
namespace CategoryTheory.Abelian end CategoryTheory.Abelian
namespace CategoryTheory.Abelian.Ext end CategoryTheory.Abelian.Ext

/-! Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Tensor product of functors, total Ext with Yoneda composition, cup product and
naturality. -/
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section


open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.GRHLean.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHLean.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHLean.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHLean.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.DirectSum _root_.Function
variable {C C'}
  [Category C]
  [Category C']
  {a b e n A}
  [Category A]
  {R}
  [Ring R]

@[ext high] lemma addCommGrp_tensor_hom_ext {A B X : Ab} {f g : .of (A ⊗[ℤ] B) ⟶ X} (h : ∀ a b,
  f (a ⊗ₜ b) =
  g (a ⊗ₜ b)) : f = g := AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective (ext' h))

attribute [local simp] Ext.comp_assoc

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.DiscreteSeries.CuspKernel.CircleMean
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.isAddHaarMeasure_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean
namespace MeasureTheory end MeasureTheory

/-! Known result: Schur orthogonality, and coefficients of integrable discrete series are cusp
forms. Orthogonality is proved for the module generated by one explicit coefficient of U(p,q).
Vanishing of constant terms is proved for any continuous integrable minimal idempotent kernel e
(with e(g⁻¹) = conj e(g) and e(1) ≠ 0) having one moment, tested on bounded
continuous functions invariant under the radical. Source: R. Godement, C. R. Acad. Sci. Paris 225
(1947) 521-523, 657-659; N. Wallach, Real Reductive Groups I (1988), ch. 7; nearest to this proof
are B. Barnes, Proc. Edinburgh Math. Soc. 23 (1980), and A. Valette, Math. Ann. 294 (1992) 277-287.

This file: Cauchy-Schwarz, Fubini along measure-preserving maps, convolution; integrable minimal
idempotent definition. Integrable idempotent kernel kills bounded continuous functions invariant
under the unipotent radical. -/

open _root_.BoundedContinuousFunction _root_.Complex _root_.ComplexConjugate _root_.ENNReal _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.ProbabilityTheory

variable {Z W X} [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure Z} {ν : Measure W}
  [NormedAddCommGroup X] {F : Z → X}

/-- Property of F : Z → X: it is strongly measurable and its norm is bounded by one constant on all
of Z. -/
structure IsBoundedMeasurable (F : Z → X) where
  stronglyMeasurable : StronglyMeasurable F
  bounded : ∃ C, ∀ y, ‖F y‖ ≤ C

attribute [fun_prop] IsBoundedMeasurable.stronglyMeasurable

instance instFactNeENNRealOfNatTop_solutions : Fact (1 ≠ ∞) := ⟨nofun⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.GaloisRep.Pseudocharacter.SemisimpleReps
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Pseudocharacters, Brauer–Nesbitt, Clifford; compact subgroups of GL_n stabilise a
lattice (known result; see Lib.GaloisRep.Pseudocharacter.FibreSum).

This file: Wedderburn tools, Brauer-Nesbitt, Clifford, representation from a trace, continuity from
the trace. -/

open _root_.Algebra _root_.ConjAct _root_.Fintype _root_.IsArtinianRing _root_.GRHLean.LinearMap _root_.LinearMap _root_.GRHLean.Matrix _root_.Matrix _root_.Pi _root_.Submodule _root_.Units

attribute [local simp ←] single_mul_left

attribute [local simp] sum_sigma Matrix.mul_assoc Matrix.mul_sum Matrix.sum_mul

variable {k G H n N B : Type} [Field k] [Group G] [Fintype n] [Fintype N] {m} {d : Fin m → ℕ}
  {r : G →* GL n k} [∀ i, NeZero (d i)]

/-- The R-algebra homomorphism from ∏_i M_{m_i}(R) to matrices indexed by the disjoint union of
the m_i, sending a family of square matrices to the block diagonal matrix. -/
@[simps!] noncomputable def blockDiagonalAlgHom {R o} {m : o → Type} [CommRing R] [DecidableEq o]
  [Fintype o] [∀ i, Fintype (m i)] : (∀ i, Matrix (m i) (m i) R) →ₐ[R] Matrix (Σ i, m i) (Σ i,
  m i) R := .mk' (by use! blockDiagonal' <;> simp [Pi.mul_def]) (by simp)

attribute [local ext] ext_linearMap

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Algebra.AdicRingHomExt
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Absolutely integrally closed rings: definition and permanence; Frobenius ring map. Normed
fields over Q_p; elementary lemmas on adic separation and completeness. Ring maps to p-adically
separated rings agree if they agree on dense elements. -/

open _root_.IsLocalization _root_.Polynomial _root_.Ideal _root_.Padic

/-- The ring endomorphism x ↦ x^(p^f) of a commutative ring B in which the prime p is zero. -/
@[simps! -fullyApplied] def frobPow {p B} [Fact (Nat.Prime p)] [CommRing B] (h : (p : B) = 0)
    (f : ℕ) : B →+* B := .mk' (powMonoidHom (p ^ f)) (by simp [add_pow_prime_pow_eq Fact.out, *])

variable {A B K}
  [CommRing A]
  [CommRing B]
  [Field K]
  {f : A →+* B}
  {P : B[X]}

variable {R}
  (N)
  [CommRing R]
  [AddCommGroup N]
  [Module R N]
  {π x y : R}
  {p n : ℕ}
  [Fact p.Prime]
  {F}
  [NormedField F]
  {S}
  [CommRing S]

lemma smodEq_span_pow_iff_dvd : x ≡ y [SMOD (span {π} ^ n • ⊤ : Ideal R)] ↔ π ^ n ∣ x - y := by
  simp [SModEq.sub_mem, span_singleton_pow, mem_span_singleton]

/-- For π in R and an R-module N, the map on sequences in N sending (x_j) to (x_j − π x_{j+1}). -/
def shiftDiff (π : R) (x : ℕ → N) j := x j - π • x (j + 1)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Algebra.RingActions
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Functoriality of adic completion; extending monoid actions to completions, localisations,
Witt vectors. -/

noncomputable section


open _root_.Ideal _root_.MulSemiringAction _root_.AdicCompletion _root_.IsLocalization _root_.Algebra _root_.Ideal.Algebra _root_.algebraMap
variable (M) {R S : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R] [CommRing S] {I J}
  (f : R →+* S) (h : I ≤ comap f J) {π : R} (x : AdicCompletion (span {π}) R)
attribute [local simp] span_singleton_pow mem_span_singleton mul_smul

/-- For a ring homomorphism f: R → S carrying the ideal I into J, the induced ring homomorphism
from the I-adic completion of R to the J-adic completion of S. -/
@[irreducible] def adicMap : AdicCompletion I R →+* AdicCompletion J S := liftRingHom J (fun n ↦
  (quotientMap _ f (by grw [← le_comap_pow, ← h])).comp (evalₐ I n)) fun e ↦ by
  ext x; simp [evalₐ, ← x.2 e, eval]; rcases x.1 _; rfl

@[simp] lemma evalₐ_adicMap n x : evalₐ J n (adicMap f h x) = quotientMap _ f (by grw [h,
    le_comap_pow]) (evalₐ I n x) := by rw [adicMap]; generalize_proofs; aesop

@[simp] lemma adicMap_algebraMap (x : R) : adicMap f h x = f x := ext_evalₐ (by simp)

variable {A B} [CommRing A] [CommRing B] [Algebra A R] (i : R →+* B) (f : M → B →+* B) (m : M)

@[simp] lemma smul_natCast' (n : ℕ) : m • (n : R) = n := smul_algebraMap m n

variable {M} [SMul M A]

instance instSMulDistribClass_solutions : SMulDistribClass M R R := ⟨by simp⟩

@[simp] lemma smul_algebraMap_eq_algebraMap_smul [SMulDistribClass M A R] (a : A) : m • (a : R) =
  ↑(m • a) := (smul' ..).symm


@[local simp] lemma evalₐ_eq_zero n : cast π ^ n ∣ x ↔ evalₐ _ n x = 0 := by simpa [evalₐ,
  -quotientEquivAlgOfEq_coe_eq_factorₐ] using! congr(x ∈ $(pow_smul_top_eq_ker_eval ⟨{π}, by simp⟩))

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Algebra.SuccessiveApprox
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Successive approximation in adically complete modules; extracting the largest power of an
element. -/


open _root_.IsHausdorff _root_.AdicCompletion _root_.Submodule
variable {R R' N M} [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N] [AddCommGroup M]
  [Module R' M] {π : R} {π' : R'}

instance instFactInjectiveForallNatShiftDiffOfIsHausdorffSpanSingletonSet [IsHausdorff (.span {π}) N] : Fact (shiftDiff N π).Injective := ⟨fun x y h ↦ funext
  (.span {π}) fun k m ↦ by induction k generalizing m <;> simp_all [Submodule.Quotient.eq,
  ← smul_sub, pow_succ', mul_smul, sub_eq_sub_iff_sub_eq_sub.1 congr($h m), smul_mem_smul]⟩

instance instFactSurjectiveForallNatShiftDiffOfIsAdicCompleteSpanSingletonSet [IsAdicComplete (.span {π}) N] : Fact (shiftDiff N π).Surjective := ⟨fun y ↦
  (map_surjective_of_mkQ_comp_surjective (f := 1 - π • .funLeft _ _ .succ) (Quot.ind (⟨·,
  SModEq.sub_mem.2 (by simp [smul_mem_smul])⟩)) (of (.span {π}) _ y)).imp'
  ((ofLinearEquiv ..).symm ∘ ·.pi _ _) ((mk_surjective _ _).forall.2 fun x h ↦
  funext (of_injective (.span {π}) _ <| by simpa [shiftDiff] using! congr(pi _ _ $h ·)))⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Analysis.HolomorphicIntegral
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Holomorphic implies analytic in several variables; analyticity of parameter integrals.
Cauchy estimate, holomorphy of parametric integrals, Mellin integrals on a strip. -/

open _root_.MeasureTheory _root_.Metric _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.Module _root_.Real _root_.GRHLean.Finset _root_.Finset _root_.AbstractMeasure _root_.Complex _root_.Set
variable {E F K} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {p : E}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K] {f : E → K → ℂ}
  {_ : MeasurableSpace K} [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

variable [R1Space K]

/-- A complex polynomial P in finitely many variables is differentiable at every x, with
derivative v ↦ ∑ᵢ (∂P/∂Xᵢ)(x)·vᵢ, given by the formal partial derivatives. -/
@[fun_prop] lemma hasFDerivAt_mvPolynomial_eval {ι} [Fintype ι] (P : MvPolynomial ι ℂ) x :
  HasFDerivAt (𝕜 := ℂ) (P.eval ·) (∑ i, (P.pderiv i).eval x • .proj i) x := by apply
  P.induction_on <;> simp [add_smul, mul_smul, ← smul_sum, apply_ite] <;> fun_prop

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Combinatorics.Average
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of combinatorics (textbook or folklore).

This file: Localisation identity for Schur polynomials; extracting Schur weights by algebraic
independence of embeddings. Means, inner product, characters, irreducible characters, group-algebra
elements of a finite group. Elementary rules for means of complex functions over finite sets and
groups. -/
seal Finset.univ Finset.sum Finset.prod

open _root_.NumberField _root_.GRHLean.Matrix _root_.Matrix _root_.Submodule _root_.Polynomial _root_.GRHLean.Finset _root_.Finset _root_.Lagrange _root_.Multiset _root_.Set _root_.NumberField.Set _root_.SetLike _root_.Fintype
variable {a ι S K R} [Fintype ι] [Fintype S] [Field K] [CommRing R] [Algebra K R]

open _root_.MvPolynomial _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.Finsupp _root_.ComplexConjugate Fint

attribute [simp↓ low] finsum_eq_sum_of_fintype

variable {G} [Group G] [Finite G] (f h : G → ℂ)

/-- The average of a complex function f on a finite set G: the sum of its values divided by the
cardinality of G. -/
noncomputable def finMean := finsum f / Nat.card G

/-- The inner product ⟨f, h⟩ of complex functions on a finite set: the average over g of conj
f(g) · h(g). -/
noncomputable def classInner := finMean fun g ↦ starRingEnd ℂ (f g) * h g

/-- For a complex function f on a finite group G, the element Σ f(g)·g of the group algebra
ℂ[G]. -/
@[simps] noncomputable def groupAlgElem : MonoidAlgebra ℂ G := ⟨Finsupp.equivFunOnFinite.symm f⟩

/-- The function f : G → ℂ is a class function: f(xgx⁻¹) = f(g) for all g, x in G. -/
@[simp] abbrev IsClassFunction := ∀ g x, f (x * g * x⁻¹) = f g

variable {α β} {ι : _} [Finite α] [Finite β] {f : α → ℂ} {g}

attribute [local simp] finMean Finset.mul_sum sum_prod_type sum_div Equiv.sum_comp

@[simp] lemma finMean_const_mul c : finMean (c * f ·) = c * finMean f := by simp [mul_div]

@[simp] lemma finMean_const [Nonempty α] c : @finMean α (fun _ ↦ c) = c := by simp

lemma finMean_prod f : @finMean (α × β) f = finMean fun x ↦ finMean (f ⟨x, ·⟩) := by simp; grind

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Geometry.ReducedClosure
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Line bundles as cocycles of functions on ring-valued points; sections, frames. Dense
complex points, reduced closure, lifting maps into closed subschemes. -/

open _root_.AlgebraicGeometry _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.IsLocalRing _root_.RingHom _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y Z : Scheme.{0}} {ι κ : Type} {t : Y ⟶ X} {U' : X.Opens} (ξ : κ → (Spec ⟨ℂ⟩ ⟶ X))

/-- For a ring homomorphism φ from ι to κ, the induced morphism of schemes from Spec κ to Spec ι. -/
noncomputable abbrev specMap [CommRing ι] [CommRing κ] (φ : ι →+* κ) :=
  Spec.map (CommRingCat.ofHom φ)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Geometry.PointFunctions
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Regular functions via functor of points: evaluation, gluing, fpqc descent of
functions. -/


open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TopologicalSpace.Opens _root_.AlgebraicGeometry.Scheme _root_.TopCat.Presheaf _root_.CategoryTheory.Hom _root_.AlgebraicGeometry.Scheme.Hom _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec
  _root_.CategoryTheory.Limits.pullback _root_.CategoryTheory.EffectiveEpi _root_.CategoryTheory.Category _root_.IsLocalRing _root_.AlgebraicGeometry.IsOpenImmersion
variable {X Y κ U A B x}
  {t : Spec A ⟶ X}
  {V : κ → X.Opens}
  (hU :
  IsAffineOpen U)
  (p : Y ⟶ X)
  (s : Γ(X, U))
  {z : Spec B ⟶ X}
  [IsLocalRing B]

instance instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions [EffectiveEpi p] [QuasiCompact p] : IsSchemeTheoreticallyDominant p :=
  ⟨by simpa using @ker_eq_bot_of_isIso _ _ _ (ExtremalEpi.isIso _ _ _ p.toImage_imageι)⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Groups.CentralProjections
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of group theory (textbook or folklore).

This file: Central idempotents of group algebras and their tensor products over product groups. -/

open Fint _root_.Function _root_.MonoidAlgebra _root_.Representation

variable {H} [Group H] {e : ℂ[H]} {V} [AddCommGroup V] [Module ℂ V] {ι} [Fintype ι] {G : ι → _}
  [∀ i, Group (G i)] [∀ i, Finite (G i)] {ρ : Representation ℂ (∀ i, G i) V} {x : ∀ i, ℂ[G i]}

lemma asAlgebraHom_eq_sum (σ : Representation ℂ H V) {e : ℂ[H]} [Fintype H] :
    σ.asAlgebraHom e = ∑ s, e.coeff s • σ s := Finsupp.sum_fintype _ _ (by simp)

attribute [local simp] Finset.prod_boole Finset.prod_univ_sum Finsupp.single_apply
  Finsupp.sum_fintype coeff_mul_apply_left one_def

/-- The multiplicative map sending (x_i), x_i in ℂ[G_i], to ⊗x_i in ℂ[∏G_i], whose coefficient
at (s_i) is the product of the coefficients x_i(s_i). -/
@[simps!] noncomputable def piTensorElem : (∀ i, ℂ[G i]) →* ℂ[∀ i, G i] :=
    ⟨⟨fun x ↦ groupAlgElem fun s ↦ ∏ i, (x i).coeff (s i), by aesop⟩, by aesop⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.ExtendColumns
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instSMulDistribClass_solutions
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation (known
result; see Lib.Adelic.Poincare.BesselSubgroup).

This file: Kronecker products, parabolic, unitriangular, Levi, parahoric subgroups; Bessel subgroups
and frame of the space. Independent columns extend to an invertible matrix; standard inclusion is
injective. -/

noncomputable section

open _root_.Fin _root_.GRHLean.Finset _root_.Finset _root_.LinearEquiv _root_.GRHLean.Matrix _root_.Matrix

/-- The shape of a hermitian space with ϱ hyperbolic planes, a summand X₀ and a vector z: the
number ϱ, a finite index set κ for X₀, and one index k₀ in κ. -/
structure Shape where (ϱ : ℕ) (κ : Type) [fintypeIndex : Fintype κ] (k₀ : κ)

attribute [instance] Shape.fintypeIndex

variable {R : Type*} [CommRing R] (𝔰 : Shape) {S} [Fintype S] {a b c : S → Type}
  (A : ∀ s, Matrix (a s) (b s) R) {R'} [CommRing R'] (φ : R →+* R') {μ}

/-- The Kronecker product of a finite family of matrices A s: the entry at (β, α) is the product
over s of the entries of A s at (β s, α s). -/
def kroneckerPi := of fun β α : ∀ _, _ ↦ ∏ s, A s (β s) (α s)

lemma kroneckerPi_mul [∀ s, Fintype (b s)] (B : ∀ s, Matrix (b s) (c s) R) : kroneckerPi (fun s ↦
  A s * B s) = kroneckerPi A * kroneckerPi B := (by simp [kroneckerPi, entrywise, prod_univ_sum])

@[simp] lemma kroneckerPi_one : @kroneckerPi R _ S _ a a (fun _ ↦ 1) = 1 :=
  Matrix.ext (by simp [kroneckerPi, prod_boole, funext_iff])

lemma kroneckerPi_map : kroneckerPi (A · |>.map φ) = (kroneckerPi A).map φ :=
  Matrix.ext (by simp [kroneckerPi])

/-- The additive character c ↦ exp(c − c̄) of ℂ, as a function. -/
def wave c := (c - starRingEnd ℂ c).exp

@[simp] lemma norm_wave c : ‖wave c‖ = 1 := by simp [wave]

variable {n : Type*} [Fintype n] {α : Type*} [LinearOrder α] (lev : n → α) {r : n → n → Prop}

/-- The subgroup of GL_n(R) of matrices that are block upper triangular for the level function
lev. -/
def parabolic : Subgroup (GL n R) := ⟨⟨⟨{g | g.1.BlockTriangular lev}, .mul⟩,
  blockTriangular_one⟩, by simp_all [blockTriangular_inv_of_blockTriangular]⟩

/-- The homomorphism sending a block upper triangular invertible matrix to its diagonal block of
level a. -/
def blockHom a : parabolic (R := R) lev →* GL {i // lev i = a} R := .toHomUnits
    ⟨⟨(·.1.1.toSquareBlock _ a), (toBlock_one_self _).trans one_classical⟩, fun g h ↦ Matrix.ext
    fun i j ↦ sum_congr_set {x | _} _ _ (by tauto) (by grind [@g.2 i, @h.2 ·, not_lt])⟩

variable {lev : n → α}
  {𝔰 : Shape}
  {Z : Matrix n n R}
  [StarRing R']
  {k}
  (W : Type)
  [CommRing W]
  [IsLocalRing W]
  (τ : Fin k → ℕ)
  (ι : S ↪ n)

attribute [simp] Subgroup.copy

/-- The leading principal minor D_l of Z: the determinant of its upper-left l × l submatrix. -/
def leadingMinor {i} Z l := ((submatrix Z (castLE (@is_le i l)) (castLE l.is_le)).det : R)

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.AdelicRingDefs
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instSMulDistribClass_solutions
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of commutative and general algebra (textbook or folklore).

Set-up used by: Gauss sums of a character of the determinant over matrix rings.

This file: Generalised inverses, factorisation through a column space, ye + bx = 1 over a field.
Linear duality: vectors agreeing under all annihilating functionals agree modulo two subspaces.
Integral vectors and matrices over a subring, generalised index, lattices, congruence levels. -/

open _root_.GRHLean.Matrix _root_.Matrix _root_.Pi _root_.Submodule

variable {k l m n} [Field k] [Fintype l] [Fintype m] [Fintype n] {x : Matrix m n k}

variable {A} [CommRing A] {R : Subring A} {l : _} {m n : Type*} {M N : Matrix m n A}
  (R' : Subring A) {g : Aˣ}

/-- The R-module R^n of vectors in A^n with all entries in R. -/
def intVectors n : Submodule R' (n → A) :=
    ⟨⟨⟨{v | ∀ i, v i ∈ R'}, by aesop⟩, by simp⟩, by simp_all [mul_mem, R'.smul_def]⟩

/-- All entries of the matrix M lie in R. -/
def IsIntMatrix (R : Subring A) {m n} (M : Matrix m n A) := ∀ i j, M i j ∈ R

attribute [local simp] IsIntMatrix mulVec_eq_sum Matrix.mul_apply mul_mem intVectors sum_mem

lemma IsIntMatrix.one : @IsIntMatrix A _ R n n 1 := by aesop

/-- The subring R is stable under the involution of A. -/
class IsStarStable (R : Subring A) [StarRing A] where star_mem {a} : a ∈ R → star a ∈ R

variable {m n : Type*} (M : Matrix m n A) [Fintype n] [StarRing A]

/-- The matrix J is hermitian and invertible. -/
class IsHermUnit (J : Matrix n n A) where (conjTranspose_eq : Jᴴ = J) (isUnit : IsUnit J)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.HaarUnique
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of real and complex analysis (textbook or folklore).

This file: Complex Gaussian integral for matrices of positive real part; linear change of variables.
Determinant is monotone in the semidefinite order; matrix Bessel inequality for contractions.
Reindexing, currying and flipping product measures preserve measure. Haar measures giving one
function integral one are equal. -/

open _root_.CStarAlgebra _root_.Complex _root_.ComplexOrder _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.Matrix _root_.Matrix _root_.MatrixOrder _root_.MeasureTheory _root_.PiLp

variable {ι} [Fintype ι] (x : ι → ℂ) {A P Q : Matrix ι ι ℂ} {Y α} {n : ι → _} [Fintype Y]
  [∀ i, Fintype (n i)] [MeasureSpace α] [SigmaFinite (@volume α _)]

open _root_.Matrix in
/-- The complex matrix A is accretive: its hermitian part is positive definite, A + A* > 0. -/
def Matrix.IsAccretive (A : Matrix ι ι ℂ) := (A + Aᴴ).PosDef

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.HuaIntegral
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instSMulDistribClass_solutions
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Known result: the Ostrowski-Taussky inequality and an upper bound for Hua's determinant integral.
Here the determinant of a complex matrix is bounded below through any positive semidefinite matrix
under twice its hermitian part. Hua's integral is given only as an upper bound, with an affine
change of the rows, in place of the exact value. Source: Ostrowski and Taussky, 1951; Hua, Harmonic
Analysis in the Classical Domains, 1963.

This file: Real Heisenberg bicharacter, Gaussian vacuum, creation and annihilation operators, Lie
algebra action. Euclidean volume normalised by Gaussian integral one; products and powers. Principal
minors: norm bound, multiplicativity, Jacobi's complementary minor theorem. Upper bound for Hua's
determinant integral; beta-type integrals. -/

noncomputable section

open _root_.GRHLean.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial _root_.MeasureTheory _root_.Real _root_.GaussianFourier _root_.GRHLean.Finset _root_.Finset _root_.Fintype
variable {ι : Type*} [Fintype ι] (ε : ι → ℤˣ) (x : ι → ℂ) (a b : ι)

/-- For signs ε, the Heisenberg datum on ℂ^ι given by the continuous unit-modulus bicharacter
β(x,y) = exp((y*εx − x*εy)/2) = exp(i Im y*εx). -/
def realHeis : Heisenberg (ι → ℂ) := by
  use fun x y ↦ ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2).exp
  repeat simp [← Complex.exp_add] <;> grind
  simp [signMatrix, dotProduct]; grind; fun_prop

/-- The function on ℂ^ι sending x to exp(−|x|²/2). -/
def realVac := (-(star x ⬝ᵥ x) / 2).exp

/-- The diagonal complex matrix P₊ with entry 1 where ε_i = 1 and 0 elsewhere; for −ε it is the
projection P₋ on the negative coordinates. -/
def posProj := diagonal fun i ↦ ite (ε i = 1) (1 : ℂ) 0

/-- For signs ε and index a, the linear operator on complex polynomials: multiplication by X_a
if ε_a = 1, otherwise −∂/∂X_a. -/
def raiseOp := ite (ε a = 1) (.mulLeft ℂ (X a)) (-(pderiv a).1)

/-- For signs ε and index a, the linear operator on complex polynomials: ∂/∂X_a if ε_a = 1,
otherwise multiplication by X_a. -/
def lowerOp := ite (ε a = 1) (pderiv a).1 (.mulLeft ℂ (X a))

/-- For indices a, b, the composite A_a∘B_b on polynomials, with A_a = X_a or −∂_a and B_b = ∂_b
or X_b according as the sign is positive or negative. -/
def glOp := raiseOp ε a * lowerOp ε b

open _root_.CStarAlgebra _root_.ComplexConjugate _root_.ComplexOrder _root_.MatrixOrder _root_.Matrix.Norms.L2Operator _root_.Function

attribute [local aesop 1%] congr

attribute [local simp] Fintype.sum_eq_zero toSquareBlockProp

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.SmoothMatrices
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of real and complex analysis (textbook or folklore).

This file: A twisted trace identity between commuting families transfers eigensystems. Double
counting of moves between weighted class sums gives proportional traces. Non-stationary phase:
uniform rapid Fourier decay with polynomial loss in a parameter. Smoothness of matrix operations and
exponential; global smooth extension of an analytic germ. -/

open _root_.Module _root_.Module.End _root_.GRHLean.LinearMap _root_.LinearMap _root_.Submodule
variable {V V' I I' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V'] {p : Submodule ℂ V} [FiniteDimensional ℂ p] {b}

open _root_.Set _root_.Finsupp _root_.MvPolynomial

open _root_.Complex _root_.Real _root_.SchwartzMap _root_.FourierTransform _root_.ContDiff _root_.MeasureTheory _root_.LineDeriv

open _root_.GRHLean.Matrix _root_.Matrix _root_.Matrix.Norms.Elementwise _root_.NormedSpace
variable {X l m o N} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype l] [Fintype m]

@[fun_prop] lemma contDiff_star : ContDiff ℝ N (starRingEnd ℂ) := (starL' ℝ).contDiff

@[fun_prop] lemma contDiff_matrix_mul [Fintype o] : ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ
    ↦ p.1 * p.2 := by unfold_projs; fun_prop [dotProduct]

@[fun_prop] lemma contDiff_conjTranspose : ContDiff ℝ N (@conjTranspose l m ℂ _) :=
  contDiff_pi' (by simp [contDiff_pi]; fun_prop)

@[fun_prop] lemma contDiff_matrix_exp : ContDiff ℝ N (NormedSpace.exp (𝔸 := Matrix m m ℂ)) :=
  open _root_.Matrix.Norms.Operator in let e : (m → m → ℂ) ≃L[ℝ] Matrix m m ℂ := .refl ..
  (e.comp_contDiff_iff.1 ((AnalyticOnNhd.contDiff fun _ _ ↦ exp_analytic _).comp e.contDiff) :)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.Embeddings
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Complex embeddings of a totally complex field come in conjugate pairs. -/

open _root_.NumberField _root_.Polynomial _root_.NumberField.ComplexEmbedding _root_.NumberField.InfinitePlace _root_.GRHLean.Finset _root_.Finset _root_.NumberField.IsTotallyComplex


variable {E} [Field E] [IsTotallyComplex E]

omit [IsTotallyComplex E] in
lemma roots_map_conjugate (P : E[X]) σ : (P.map (conjugate σ)).roots = (P.map σ).roots.map star :=
  (P.map_map ..).rec ((IsAlgClosed.splits _).roots_map _)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.QuadField
attribute [-instance] _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Imaginary quadratic field Q(√-d): degree, CM structure, integers, different, quadratic
character. -/

noncomputable section

open _root_.NumberField _root_.Complex _root_.Polynomial _root_.NumberField.InfinitePlace _root_.Module _root_.IntermediateField _root_.AddChar


variable {N} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-- For an odd prime d, the number γ − Re L'/L(1, χ), with γ Euler's constant and χ the Legendre
symbol modulo d. -/
def chowlaSelbergConst := .eulerMascheroniConstant - (logDeriv (entireL (@quadTwist 1 1 d _)) 1).re

attribute [local simp] neg_eq_self NeZero.ne NeZero.pos mul_pow RingOfIntegers.ext_iff
attribute [local simp ←] ofReal_pow

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.LocalGL.Green.MackeyFormula
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Similarity classes of matrices, class functions, parabolic induction product, rank parts,
means. Class functions under parabolic induction form a commutative ring; constant one is
invertible. Block means (coproduct), cuspidality, inner product, adjoints, Brauer lift, cuspidal
function. Group order times a central idempotent of the group algebra is a character. Mackey
formula: block means are multiplicative for parabolic induction. -/

noncomputable section

open _root_.Submodule _root_.ComplexConjugate Fint _root_.Fintype _root_.Function _root_.LinearEquiv _root_.GRHLean.LinearMap _root_.LinearMap _root_.Module _root_.MonoidAlgebra
  _root_.Polynomial _root_.Quot _root_.QuotientAddGroup _root_.Ring _root_.LinearMap.BilinForm

variable (k) [Field k]

variable {k}
  {V}
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
  (g : Module.End k V)

variable {k V V' : Type*}
  [Field k]
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
  [AddCommGroup
  V']
  [Module k V']
  [Module.Finite k V']
  {g : Module.End k V}
  {g' : End k V'}
  (e : V
  ≃ₗ[k] V')
  (g₁ : End k V)
  (p : V →ₗ[k] _)
  (hp : ∀ x, p (g x) =
  g' (p x))

instance fintypeLinearHom [Finite k] : Fintype (V →ₗ[k] V') := @.ofFinite _ (finite_of_finite k)

attribute [local simp] LinearMap.toMatrix_apply SetLike.ext_iff

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.LocalGL.Green.FrobeniusOrbits
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Definitions for Green's characters of GL_n(k): τ_P, Ξ_c, labels, χ∘det, the reflection sum and
the idempotents e_c. Then general lemmas on powers and Frobenius orbits of roots (textbook or
folklore).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Definitions: labels, cuspidal Green characters, their products, determinant characters,
idempotents. Roots of an irreducible polynomial over a finite field form a Frobenius orbit. -/

noncomputable section

open _root_.Polynomial _root_.Classical Fint _root_.Function _root_.Real _root_.UniqueFactorizationMonoid _root_.FiniteField _root_.Nat _root_.Multiset
variable {k} [Field k] [Finite k] {K} [Field K] [Algebra k K] (T : MulChar K ℂ) {n} [Fintype n]
  (Q r : ℕ) (P c : k[X]) (χ : MulChar k ℂ)

/-- c is a label of degree r: a monic squarefree polynomial over k of degree r with nonzero
constant term. -/
def IsLabel := c.Monic ∧ Squarefree c ∧ c.natDegree = r ∧ c.coeff 0 ≠ 0

/-- The element ∑ χ(det h)⁻¹ h of ℂ[GL_n(k)], summed over the invertible h of the form 1 + u lᵀ,
u a column vector. -/
def reflectionSum l := groupAlgElem fun h : GL n k ↦
  ite (∃ u, h.1 = 1 + .vecMulVec u l) (χ⁻¹ h.1.det) 0

variable {k K : _} [Field k] [Finite k] [Field K] [Algebra k K] {P : k[X]} (hP : Irreducible P) {x :
  K} (hx : aeval x P = 0)

@[simp] lemma pow_pred_eq_one_iff {Q} (hQ : 2 ≤ Q) : x ^ (Q - 1) = 1 ↔ x ≠ 0 ∧ x ^ Q = x := by
  grind [pow_sub₀, zero_pow]

@[simp] lemma algebraMap_pow_card_pred_eq_one (a : kˣ) : algebraMap k K a ^ (.card k - 1) = 1 :=
  card_units k ▸ mod_cast by simp

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.LocalGL.Green.CuspidalInnerProduct
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instSMulDistribClass_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: The Brauer lift is a virtual character, and cuspidal times Steinberg is induced
from a torus. Without Brauer induction, the character induced from the Coxeter torus is divided by
the Steinberg character, taken as a Möbius function on semisimple classes, compatibly with the
Galois action. Only the vanishing half of Crapo's theorem appears. Source: Green 1955, Thm 1; T. A.
Springer, Sém. Bourbaki 441 (1973/74), 1.1-1.7; for Steinberg times torus character, R. Carter,
Finite groups of Lie type (1985), 7.4.5, as cited by Hiss-Zalesski; for the vanishing of the Möbius
number off semisimple modules, P. Hall's lemma, D. Krasula, arXiv 2403.05656, Lemma 23, and H.
Crapo's complementation theorem (1966).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Naming characters of F_Q^× by field elements; multiplicativity and norm compatibility.
Cuspidal character times Steinberg is induced from the Coxeter torus. -/

open _root_.IntermediateField _root_.Complex _root_.ComplexConjugate _root_.GRHLean.Finset _root_.Finset _root_.IsGalois _root_.LinearEquiv _root_.Module _root_.MulChar
  _root_.Polynomial _root_.Units _root_.LinearMap.GeneralLinearGroup

variable {k K : Type*}
  [Field k]
  [Finite k]
  [Field K]
  [Algebra k K]
  (T)
  {Q m}
  {x y z : K}
  (hQ : 2 ≤ Q)
  (hx : x ^ (Q - 1) = 1)
  (η : K → ℂ)

include hQ hx

omit hQ hx

open Fint

instance instFactPrimeRingChar_solutions : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.LocalGL.Green.LabelDegree
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instSMulDistribClass_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Its files treat
only cuspidal characters and their products over squarefree polynomials, named through a fixed
character of the algebraic closure. It gives orthonormality, a degree bound, twisting and vanishing,
and Hall polynomials do not appear. Source: J. A. Green, The characters of the finite general linear
groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all matrices, Z. Chen, arXiv
2408.06191, Prop. 3.2.

This file: Induction on squarefree labels; lower bound from the degree of Green's characters. -/


open _root_.Module _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.Finset _root_.Finset _root_.Complex _root_.Fintype _root_.ComplexOrder _root_.GRHLean.LinearMap _root_.LinearMap _root_.Matrix.GeneralLinearGroup _root_.LinearMap.GeneralLinearGroup
variable {k n : Type _}
  {r : ℕ}
  (K : Type _)
  [Field k]
  [Finite k]
  [Field K]
  [Algebra k K]
  {T : MulChar K ℂ}
  [Fintype n]
  {c : Polynomial k}

omit [Finite k] in
@[elab_as_elim] lemma IsLabel.induction_irreducible_mul [IsAlgClosed K] {p : ℕ → _ → Prop} (hc :
  IsLabel r c) (h1 : p 0 1) (h : ∀ P r c (ξ : K), P.Monic → Irreducible P → P.coeff 0 ≠ 0 →
  P.aeval ξ = 0 → p r c → p (P.natDegree + r) (P * c)) : p r c := by
  induction r using Nat.strongRec generalizing c
  obtain _ | ⟨P, n, i, c, rfl⟩ := not_or_of_imp c.exists_monic_irreducible_factor <;>
    simp_all [IsLabel, hc.1.isUnit_iff, squarefree_mul_iff]
  grind [i.natDegree_pos, n.of_mul_monic_left, n.natDegree_mul,
    IsAlgClosed.exists_aeval_eq_zero K P i.degree_pos.ne']

attribute [local simp] finMean NeZero.ne prod_range_succ

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.Crystalline.NonUnitalUnits
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of commutative and general algebra (textbook or folklore).

Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (known
result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Sums over coset representatives are invariant under left translation. Galois descent:
invariants span vectors fixed by a Galois-closed subgroup of finite index (semilinear actions).
Spanning set contains a basis of columns; units along non-unital ring maps. -/

/-- For a ring homomorphism f: K → R that need not preserve 1, the homomorphism of unit groups x
↦ 1 + f(x − 1). -/
@[simps! apply_val] def unitsMapNonUnital {K R} [Ring K] [Ring R] (f : K →ₙ+* R) := Units.map
    ⟨⟨fun x ↦ 1 + f (x - 1), by simp⟩, by noncomm_ring [← map_mul, ← map_add, implies_true]⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.AbelianScheme.KernelRing
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion
(known result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Abelian schemes with ring action, translations, Picard pairing, parallelogram law:
definitions. Spec of algebras as schemes over a ring; full faithfulness. Kernel of a finite
homomorphism is the spectrum of a finite algebra. -/

noncomputable section

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Adjunction
  _root_.CommRingCat _root_.CategoryTheory.Over _root_.Equiv _root_.CategoryTheory.Obj _root_.CategoryTheory.AddMonObj _root_.CategoryTheory.AddGrpObj _root_.Functor _root_.GRHLean.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.MorphismProperty
variable {S S' : Scheme.{0}} (b : S' ⟶ S) (O : outParam Type) [CommRing O] (A : Over S)

attribute [instance] Hom.addCommGroup

export AddMonObj (comp_add add_comp comp_nsmul nsmul_comp comp_zero)

variable {A B T X Y : Over S}
  {R : outParam _}
  [CommRing R]
  (c : R)
  (f : A ⟶ B)

variable {f}

attribute [simp] comp_add add_comp comp_neg comp_sub sub_comp comp_nsmul
  nsmul_comp comp_zsmul zsmul_comp

variable (x y : T ⟶ A)
  (f : X ⟶ Y)
  (z : 𝟙_ _ ⟶ A)

instance instIsIsoSchemeLeftOfOver_solutions [IsIso f] : IsIso f.left := map_isIso (forget S) f

instance instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions [IsProper X.hom] [IsSeparated Y.hom] : IsProper f.1 := by simp_all [IsProper.of_comp _ Y.3]

instance instSmoothOfRelativeDimensionSndScheme_solutions {X Y S d} f g [@SmoothOfRelativeDimension d X S f] :
    @SmoothOfRelativeDimension d _ Y (Limits.pullback.snd f g) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange d).1 (.of_hasPullback ..) ‹_›

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.ThetaModuli.CutOutIdeals
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.isAddHaarMeasure_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
(known result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Flatness over a local ring from constant Hilbert ranks, by standard monomials and
determinants. -/

noncomputable section


open _root_.AddSemigroupIdeal _root_.Finsupp _root_.Set
variable {ι κ J A k K : Type} [CommRing A] [Field k] (φ : A →+* k) {d : ℕ}
  (T : Ideal (MvPolynomial J A)) [Finite J] [IsLocalHom φ]

instance instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions : Fintype (@degree J ℕ _ ⁻¹' {d}) := (finite_of_degree_eq d).fintype

/-- For a subgroup T of an additive group G, the integer part of the square root of the number
of y in G with r^j y in T. -/
def thetaRanks {G} [AddGroup G] (T : AddSubgroup G) (r j : ℕ) :=
  (Nat.card {y // r ^ j • y ∈ T}).sqrt

open _root_.MvPolynomial _root_.Module _root_.Submodule _root_.Ideal.Quotient _root_.Classical _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.LinearMap _root_.LinearMap _root_.Finite _root_.Set.Finite _root_.Module.Finite

attribute [local simp] map_eval coeff_map eq_zero_iff_mem coeff_sum Matrix.map RingHom.map_det
  Finset.prod_eq_zero_iff

instance instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule : Module.Finite A (homogeneousSubmodule J A d) := of_fg (homogeneousSubmodule_fg ..)

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.Uniformisation.LieExponential
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.conjugate_ne_self _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Theta functions on complex tori, Riemann form, semicharacters, Heisenberg translations,
basic API. Exponential map of a compact commutative complex Lie group has lattice kernel. -/

noncomputable section

section


open _root_.Complex _root_.GRHLean.LinearMap _root_.LinearMap _root_.Submodule _root_.FourierTransform

open scoped _root_.Real

instance instSMulCommClassComplexReal_solutions : SMulCommClass ℂ ℝ ℂ := inferInstance

instance instContinuousAddComplex_solutions : ContinuousAdd ℂ := inferInstance

/-- The standard additive character of the reals, as a complex exponential. -/
@[simp] lemma coe_fourierChar_eq_exp t : 𝐞 t = exp (2 * π * I * t) := by
  simp [Real.fourierChar_apply, mul_right_comm]

/-- A finite-dimensional complex normed space. -/
class FinComplexSpace V extends NormedAddCommGroup V, NormedSpace ℂ V, Module.Finite ℂ V

attribute [instance 100] FinComplexSpace.toNormedAddCommGroup FinComplexSpace.toNormedSpace

instance instFinComplexSpaceComplex : FinComplexSpace ℂ where

instance instFinComplexSpaceForallOfFintype {ι V} [Fintype ι] [FinComplexSpace V] : FinComplexSpace (ι → V) where

variable {V V'} [FinComplexSpace V] [FinComplexSpace V'] (L : Submodule ℤ V)

instance instFinComplexSpaceProd : FinComplexSpace (V × V') where

attribute [local simp] exp_add exp_neg mul_add mul_pow ofLinearComb
  exp_eq_one_iff mul_div Real.pi_pos add_div exp_sub funext_iff fieldEq
  add_right_comm 

attribute [local simp ←] exp_nsmul zsmul_eq_mul'

attribute [-simp] ofReal_div

end

open _root_.Filter _root_.Topology _root_.Submodule _root_.GRHLean.AddSubgroup _root_.AddSubgroup _root_.tangentConeAt _root_.Ultrafilter

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Construction.SubmoduleNormedSpace
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.conjugate_ne_self _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Elementary identities for the Heisenberg bicharacter and the vacuum function. Heisenberg
representation twisted by a group element preserving the cocycle. Shortcut instance: a complex
subspace of a normed space is normed. -/

attribute [simp] Heisenberg.norm_eq_one Heisenberg.self_eq_one Heisenberg.Rep.norm_map
  Heisenberg.Rep.mul Heisenberg.MultiplierAction.Δ_one Heisenberg.MultiplierAction.Δ_inv

attribute [fun_prop] Heisenberg.cont Heisenberg.Rep.cont

variable {W} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} {X} [NormedAddCommGroup X]
  [NormedSpace ℂ X] (R : H.Rep X) (x y w) {_ : MeasurableSpace W} {μ e}

namespace Heisenberg

@[simp] lemma β_ne_zero : H.β x y ≠ 0 := by simp [← norm_pos_iff]

@[simp] lemma β_zero_left : H.β 0 y = 1 := by simpa using H.2 0 0 y

@[simp] lemma β_mul_β : H.β x y * H.β y x = 1 := by simpa [↓H.2, H.3] using H.4 (x + y)

@[simp] lemma β_zero_right : H.β y 0 = 1 := by simpa using H.3 y 0 0

@[simp] lemma β_neg_left : H.β (-x) y = H.β y x := inv_unique (by simp [← H.2]) (β_mul_β ..)

@[simp] lemma β_neg_right : H.β x (-y) = H.β y x := by rw [← β_neg_left, neg_neg]

@[simp] lemma conj_β : starRingEnd ℂ (H.β x y) = H.β y x := by simp [← Complex.inv_eq_conj, field]

@[simp] lemma Rep.rho_zero_apply : R.ρ 0 w = w := eq_of_norm_sub_eq_zero (by simp [← R.3 0])

end Heisenberg

variable {W : _} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} [MeasurableSpace W] {μ e
  X : _} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X) {G} [Group G] [TopologicalSpace G]
  [DistribMulAction G W] [ContinuousSMul G W] {c} (A : H.MultiplierAction μ e G c)

/-- For a Heisenberg representation ρ, an action A of G on W preserving β, and g in G, the
Heisenberg representation x ↦ ρ(gx) on the same space. -/
@[simps] def Heisenberg.Rep.moveBy (g : G) : H.Rep X :=
  ⟨(R.ρ <| g • ·), by simp [A.1], by simp, by fun_prop⟩

@[simp] lemma Heisenberg.Rep.moveBy_one : R.moveBy A 1 = R := by simp [moveBy]

noncomputable instance instNormedSpaceComplexSubmoduleElem {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Submodule ℂ E) :
    @NormedSpace ℂ V _ NormedAddCommGroup.toSeminormedAddCommGroup := V.normedSpace

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.GaussSum.LocalHomUnit
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Gauss sums of a character of the determinant over matrix rings (known result; see
Lib.Weil.GaussSum.ShearInvariance).

This file: Finite Fourier inversion on matrices; Gauss sums of primitive determinant characters.
GL_n transitive on unimodular vectors, index of stabiliser; iterated composition of maps. Iterated
tensor products, pure tensors, multilinear extension of a composite of maps. Local ring
homomorphisms reflect invertibility of matrices. -/

open _root_.AddChar _root_.GRHLean.Finset _root_.Finset _root_.Function _root_.GRHLean.Matrix _root_.Matrix _root_.MulAction _root_.GRHLean.TensorProduct _root_.TensorProduct

variable {R a N} [CommRing R] [Fintype R] [Fintype a] [Fintype N] {ψ : AddChar R ℂ} (ψ' : AddChar R
  ℂ) {χ : MulChar R ℂ} {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (f : Matrix N a R → ℂ) {n} [Fintype n]

include hψ

/-- For linear maps L_i : M_i → M_{i+1}, the composite L_{j−1} ∘ ⋯ ∘ L_0 : M_0 → M_j; the
identity for j = 0. -/
def compUpTo {M : ℕ → _} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    (L : ∀ j, M j →ₗ[R] M (j + 1)) : ∀ j, M 0 →ₗ[R] M j | 0 => .id | j + 1 => L j ∘ₗ compUpTo L j

end GRHLean
end

section
-- module Solutions.GRHLean.New.TwistedHecke.InterlacingCone
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.isAddHaarMeasure_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Dimension bounds mod p from flags and a cone volume (see New.TwistedHecke.Counting).

This file: Cyclic interlacing cone volume as a signed sum over permutations, via determinant of
indicators. The cyclic interlacing cone fills the share of one flag in volume. -/

open _root_.Fin _root_.GRHLean.Finset _root_.Finset _root_.Set _root_.ENNReal _root_.Equiv _root_.Fintype _root_.GRHLean.LinearMap _root_.LinearMap _root_.GRHLean.Matrix _root_.Matrix _root_.MeasureTheory _root_.Tuple

variable {k m : ℕ} {T : Type} [Add T] [One T] (v : T → Bool) (P : ℝ) (k' : ℕ)

/-- For permutations σ_j, the linear map ν ↦ β with β(b,j) = ±(P·ν(b,j+1) − ν(σ_j b, j)), the
sign being + if v j is true and − otherwise. -/
@[simps!] def permStep (σ : T → Perm (Fin k)) : Module.End ℝ (Fin k × T → ℝ) := .pi fun x ↦
  ite (v x.2) (1 : ℝ) (-1) • (P • .proj (x.1, x.2 + 1) - .proj (σ x.2 x.1, x.2))

end GRHLean
end


