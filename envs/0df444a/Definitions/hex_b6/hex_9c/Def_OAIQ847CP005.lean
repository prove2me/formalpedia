-- Prove2me | Definitions.hex_b6.hex_9c.Def_OAIQ847CP005
-- name    : OAIQ847CP005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:19:16.568511+00:00
-- url     : https://prove2.me/theorems/b69cccaa-c778-5112-bdf2-93e4dd8e88b6
-- title:
--   Definitions bundle OAIQ847CP005 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1306 declarations of OpenAI's Lean: 446 definitions, 69 inductive types or structures, 55 instances and 736 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Arc.Family`, `OAI.NumberTheory.Transcendence.Arc.Family.EdgeBound`, `OAI.NumberTheory.Transcendence.Arc.Family.Reads`, `OAI.NumberTheory.Transcendence.Arc.Family.Route`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.Spot`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.Tame`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.centers`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.entrance`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.hol`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.linePath`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.scene`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.slot`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.spotsPerm`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.tag`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.terrain`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.view`, `OAI.NumberTheory.Transcendence.Arc.Family.Route.ρ`, `OAI.NumberTheory.Transcendence.Arc.Family.label`, `OAI.NumberTheory.Transcendence.Arc.Family.mark`, `OAI.NumberTheory.Transcendence.Arc.Family.o`, `OAI.NumberTheory.Transcendence.Arc.Family.p`, `OAI.NumberTheory.Transcendence.Arc.Family.pin`, `OAI.NumberTheory.Transcendence.Arc.Family.transport`, `OAI.NumberTheory.Transcendence.Arc.Prepared`, `OAI.NumberTheory.Transcendence.Arc.Slot`, `OAI.NumberTheory.Transcendence.Arc.Slot.Controlled`, `OAI.NumberTheory.Transcendence.Arc.Slot.Scene`, `OAI.NumberTheory.Transcendence.Arc.Slot.Scene.D`, `OAI.NumberTheory.Transcendence.Arc.Slot.Scene.ins`, `OAI.NumberTheory.Transcendence.Arc.Slot.Scene.out`, `OAI.NumberTheory.Transcendence.Arc.Slot.Scene.thru`, `OAI.NumberTheory.Transcendence.Arc.Slot.gate`, `OAI.NumberTheory.Transcendence.Arc.Slot.lifted`, `OAI.NumberTheory.Transcendence.Arc.Terrain`, `OAI.NumberTheory.Transcendence.Arc.Terrain.Match`, `OAI.NumberTheory.Transcendence.Arc.Terrain.Moderate`, `OAI.NumberTheory.Transcendence.Arc.Terrain.localMat`, `OAI.NumberTheory.Transcendence.Arc.Terrain.localRead`, `OAI.NumberTheory.Transcendence.Arc.Terrain.localWrite`, `OAI.NumberTheory.Transcendence.Arc.Terrain.test` and 475 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Arc_Arithmetic`, `Transcendence_Arc_Basic`, `Transcendence_Arc_Cyclic`, `Transcendence_Arc_Preparation`, `Transcendence_Arc_Route`, `Transcendence_Arc_RouteHol`, `Transcendence_Arc_RouteLabels`, `Transcendence_Arc_RouteScene`, `Transcendence_Arc_Scene`, `Transcendence_Arc_SlotGate`, `Transcendence_Arith_Adelic_Basic`, `Transcendence_Arith_AlgHeight_Basic`, `Transcendence_Arith_AlgHeight_Defs`, `Transcendence_Arith_AlgHeight_Degree`, `Transcendence_Arith_AlgHeight_Logs`, `Transcendence_Arith_AlgHeight_Mv`, `Transcendence_Arith_AlgHeight_Operations`, `Transcendence_Arith_Place_Approx`, `Transcendence_Basic`, `Transcendence_CurvePeriods_Approx_Spec`, `Transcendence_CurvePeriods_Armory_ArcPrimitives`, `Transcendence_CurvePeriods_Armory_Assembly`, `Transcendence_CurvePeriods_Armory_Defs`, `Transcendence_CurvePeriods_Armory_Path`, `Transcendence_CurvePeriods_Boost_Approx`, `Transcendence_CurvePeriods_Boost_Spec`, `Transcendence_CurvePeriods_Boost_Stage`, `Transcendence_CurvePeriods_Bridge_Affine`, `Transcendence_CurvePeriods_Bridge_Clock`, `Transcendence_CurvePeriods_Bridge_Exchange`, `Transcendence_CurvePeriods_Bridge_Game`, `Transcendence_CurvePeriods_Bridge_Joint`, `Transcendence_CurvePeriods_Bridge_Recovery`, `Transcendence_CurvePeriods_Bridge_Spec`, `Transcendence_CurvePeriods_Bridge_Tracking`, `Transcendence_CurvePeriods_Core_Growth`, `Transcendence_CurvePeriods_Core_Pace`, `Transcendence_CurvePeriods_Geometry_Height`, `Transcendence_CurvePeriods_Geometry_Joint`, `Transcendence_CurvePeriods_Geometry_Results`, `Transcendence_CurvePeriods_Geometry_Wedge`, `Transcendence_CurvePeriods_Projective_Descent`, `Transcendence_CurvePeriods_Projective_Proof`, `Transcendence_CurvePeriods_Projective_Spec`, `Transcendence_CurvePeriods_RootI`, `Transcendence_Curves_Algebra`, `Transcendence_Curves_ComparisonSpec`, `Transcendence_Curves_Continuation_Display`, `Transcendence_Curves_Continuation_Spec`, `Transcendence_Curves_Continuation_System`, `Transcendence_Curves_Continuation_Tracing`, `Transcendence_Curves_Cover_Analytic`, `Transcendence_Curves_Cover_Branch`, `Transcendence_Curves_Cover_Defs`, `Transcendence_Curves_Cover_FrameDefs`, `Transcendence_Curves_Cover_RET`, `Transcendence_Curves_Cover_Splitting`, `Transcendence_Curves_Cover_Tame`, `Transcendence_Curves_Integrals_Comparison`, `Transcendence_Curves_Integrals_FormalHeight`, `Transcendence_Curves_Integrals_FormalHol`, `Transcendence_Curves_Integrals_HolMat`, `Transcendence_Curves_Integrals_Holonomy`, `Transcendence_Curves_Integrals_OneForm`, `Transcendence_Curves_Integrals_PathDeriv`, `Transcendence_Curves_Localization_Defs`, `Transcendence_Curves_Localization_Geometry`, `Transcendence_Curves_Paths_BasisSpec`, `Transcendence_Curves_Paths_Covering`, `Transcendence_Curves_Paths_GalMatrix`, `Transcendence_Curves_Paths_GalRel`, `Transcendence_Curves_Paths_Matrices`, `Transcendence_Curves_Paths_Monodromy`, `Transcendence_Curves_Paths_PathBasis`, `Transcendence_Curves_Paths_ProBetti`, `Transcendence_Curves_Paths_ProPath`, `Transcendence_Curves_Paths_Sheets`, `Transcendence_Curves_Paths_TWordsBasis`, `Transcendence_Curves_Paths_TWordsCore`, `Transcendence_Curves_Paths_TWordsTopology`, `Transcendence_Curves_PeriodDefs`, `Transcendence_Curves_Punctured`, `Transcendence_Curves_RCost_Split`, `Transcendence_Curves_Taylor_Analytic`, `Transcendence_Curves_Taylor_Basic`, `Transcendence_Curves_Taylor_FiberMap`, `Transcendence_Curves_Taylor_Spectral`, `Transcendence_Curves_Taylor_Transfer`, `Transcendence_Curves_Taylor_TransferChart`, `Transcendence_Deep_CDGASh_Defs`, `Transcendence_Deep_CDGASh_Raw`, `Transcendence_Deep_Comonad_Finite`, `Transcendence_Eff_ExternalDefs`, `Transcendence_Fields_Automorphism`, `Transcendence_Fields_TopAuto`, `Transcendence_Geo_Betti_Frame`, `Transcendence_Geo_Betti_Path`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_Geo_ModSh_Map`, `Transcendence_Geo_ModSh_Sections`, `Transcendence_Geo_Simplicial_Shuffle`, `Transcendence_Geo_Topos_Basic`, `Transcendence_Geo_Topos_Defs`, `Transcendence_Geo_Topos_Diagram`, `Transcendence_Geo_Topos_Geom`, `Transcendence_Groups_Group_Relations`, `Transcendence_MatrixApprox_Defs`, `Transcendence_MatrixApprox_Height`, `Transcendence_MatrixApprox_Route`, `Transcendence_MixedTate_Cell_CohNat`, `Transcendence_MixedTate_Cell_Map`, `Transcendence_Shared_BlockHull`, `Transcendence_Shared_QbarEmbedding`.
--
--   **Imports.** It imports the bundles `OAIQ847CP000`, `OAIQ847CP001` and `OAIQ847CP002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP011`, `OAIQ847CP012` and `OAIQ847CP013`; the statements `OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled_q847`, `OAI_NumberTheory_Transcendence_Curves_Perfect_assembled_q847`, `OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled_q847` and `OAI.NumberTheory.Transcendence.Curves.ProGalois.assemblyStep_q847`; the proof of `OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled_q847`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_09.hex_22.Def_OAIQ847CP000
import Definitions.hex_af.hex_47.Def_OAIQ847CP001
import Definitions.hex_96.hex_79.Def_OAIQ847CP002

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute logarithmic Weil heights of algebraic data in an arbitrary ambient field

These definitions support Diophantine measures on complex tuples (P1, P2, P4) and
`p`-adic tuples (P5). Indices need not be finite as long as the range is:
for example one can apply `affineHeight` to a polynomial coefficient function.
Natural logarithms throughout; to convert the height to bits divide by `Real.log 2`.

A height here should be used only for families with finite range of elements algebraic
over ℚ; elsewhere consider it junk. We specify it directly via the number field generated
by the entries. Field-independence (invariance when computing the normalized height
in any larger number field) is a theorem, not part of the definition.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {K ι : Type*} [Field K] [CharZero K]

/-- Absolute logarithmic height. -/
def height (x : K) : ℝ := affineHeight (fun _ : Unit ↦ x)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common field -/

namespace OAI.NumberTheory.Transcendence

instance instIsAlgClosedSubtypeComplexMemIntermediateFieldRatQbar : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI.NumberTheory.Transcendence
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Punctured
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Segment paths

Path class helpers; direct (short, for nearby points) paths in the
punctured plane. To test analyticity of a path transport `T` at `x : U A`
one can use
`AnalyticAt ℂ (fun z => T (direct x (toU A z))) (x : ℂ)`.
-/

section
noncomputable section

open Set Filter Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves

/-! ## More identities of the path groupoid -/
namespace πpath

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}

lemma cast_trans {x' y' z' : X} (p : πpath x y) (q : πpath y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  subst x' y' z'; simp

end πpath

/-! ## Segment homotopies and paths -/
section segments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}

lemma πpath.allEq_of_convex {x y : s} (hs : Convex ℝ s)
    (p q : πpath x y) : p = q := by
  induction p with | mk p =>
    induction q with | mk q =>
      exact πpath.eq_of_convex hs (Subset.refl _) (fun b => (p b).prop) (fun b => (q b).prop)

variable {x y z : s}

lemma segPath_trans (ht : Convex ℝ t) (hts : t ⊆ s)
    (hx : (x : E) ∈ t) (hy : (y : E) ∈ t) (hz : (z : E) ∈ t) :
    (segPath x y ((ht.segment_subset hx hy).trans hts)).trans
        (segPath y z ((ht.segment_subset hy hz).trans hts)) =
      segPath x z ((ht.segment_subset hx hz).trans hts) := by
  let X : t := ⟨x, hx⟩
  let Y : t := ⟨y, hy⟩
  let Z : t := ⟨z, hz⟩
  let p := segPath X Y (ht.segment_subset hx hy)
  let q := segPath Y Z (ht.segment_subset hy hz)
  let r := segPath X Z (ht.segment_subset hx hz)
  let i := ContinuousMap.inclusion hts
  change (p.map i).trans (q.map i) = r.map i
  rw [← πpath.map_trans, πpath.allEq_of_convex ht (p.trans q) r]

end segments

/-! ## Punctured line -/
variable (A : Finset ℂ)

variable {A}

lemma coe_toU {z : ℂ} (h : z ∈ U A) : (toU A z : ℂ) = z := by rw [toU_of_mem h]

lemma map_coe_nhds_U (x : U A) :
    map (fun y : U A => (y : ℂ)) (𝓝 x) = 𝓝 (x : ℂ) :=
  (map_nhds_subtype_val x).trans ((isOpen_U A).nhdsWithin_eq x.prop)

lemma map_toU_nhds (x : U A) :
    map (toU A) (𝓝 (x : ℂ)) = 𝓝 x := by
  rw [← map_coe_nhds_U, map_map]
  simp [Function.comp_def]

lemma tendsto_toU (x : U A) : Tendsto (toU A) (𝓝 (x : ℂ)) (𝓝 x) :=
  (map_toU_nhds x).le

/-! ## Direct paths -/

variable {x y z : U A}

lemma direct_trans {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    (hx : (x : ℂ) ∈ s) (hy : (y : ℂ) ∈ s) (hz : (z : ℂ) ∈ s) :
    (direct x y).trans (direct y z) = direct x z := by
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU),
    direct_eq ((hs.segment_subset hy hz).trans hsU),
    direct_eq ((hs.segment_subset hx hz).trans hsU)]
  exact segPath_trans hs hsU hx hy hz

lemma direct_cast {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    (direct x y).cast hx hy = direct x' y' := by subst x' y'; simp

lemma eventually_direct_trans (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ z in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun z hz => direct_trans hc hsub hx hy hz

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Localization_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}

/-! ## Quantitative geometry -/

/-- In the closed core (intended for `R > 0`). -/
structure InCore (R : ℝ) (x : U A) : Prop where
  norm_le : ‖(x : ℂ)‖ ≤ R
  le_dist {a : ℂ} : a ∈ A → 1 / R ≤ dist (x : ℂ) a

def core (A : Finset ℂ) (R : ℝ) : Set (U A) := {x | InCore R x}

/-- Endpoints in core, near each other relative to all punctures.
In particular, `direct x y` is given by the segment. The segment
itself needn't lie in the same core. -/
structure Edge (R : ℝ) (x y : U A) : Prop where
  source : InCore R x
  target : InCore R y
  left {a : ℂ} : a ∈ A → dist x y ≤ dist (x : ℂ) a / 2
  right {a : ℂ} : a ∈ A → dist x y ≤ dist (y : ℂ) a / 2

/-! ## Localization packet -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximation modulo low rank: shared definitions

`Near r h A B` means the matrices over a normed field differ by
a sum of a matrix of rank at most `r` and a matrix with entries of
norm at most `exp h`. No norm bound on the low rank part is required.

Absolute rather than relative rank; natural logs throughout. Keep
track that a sum over `d` terms may cost `Real.log d` in norm.

`Coord m n K` packages a change of coordinates from `n` to `m`.
`piKronecker` is the finite family variant of the Kronecker product.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

variable {m n K : Type*}

namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]

/-- Both directions of a change satisfy an entrywise bound. -/
def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv

end Coord

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analytic continuation packets — specification

Shared analytic lemma for the jet constructions with curve transports.

A system on a punctured line transports columns and gives holomorphic frames locally.
To transfer a vector of scalar jets along a chain, first multiply by the Taylor series
of the initial frame, then use a universal jet continuation matrix (binomial translations
in global coordinates), then multiply by the Taylor series of the inverse final frame.
This recipe is arithmetic given arithmetic Taylor coefficients and chain points.

The result models actual transport at high precision on projecting to low modes.
More subtly, *even before projecting*, there is a model operator, a sum of transports
tensor arbitrary jet-register operators, differing at extremely high precision modulo low
rank. Its paths are controlled and it behaves the same way on low modes.

No fixed-dimensionality hypothesis; quantitative statement below.
-/

noncomputable section
open Filter
open scoped Kronecker

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel MatrixApprox

structure System (A : Finset ℂ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  T : ∀ {x y : U A}, πpath x y → Matrix ι ι ℂ
  refl (x) : T (.refl x) = 1
  trans {x y z} (p : πpath x y) (q : πpath y z) : T (p.trans q) = T q * T p
  analytic (x : U A) (i j : ι) :
    AnalyticAt ℂ (fun z => T (direct x (toU A z)) i j) (x : ℂ)
  analytic_rev (x : U A) (i j : ι) :
    AnalyticAt ℂ (fun z => T (direct (toU A z) x) i j) (x : ℂ)

variable {A : Finset ℂ} {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]

/-- The vertices `z 0`, ..., `z t` form a chain in the radius-`R` core. -/
structure Chain (R δ : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  inCore {i : ℕ} (hi : i ≤ t) : InCore R (z i)
  dist_le {i : ℕ} (hi : i < t) : dist (z i) (z (i+1)) ≤ δ

def path : (t : ℕ) → (z : ℕ → U A) → πpath (z 0) (z t)
  | 0, z => .refl (z 0)
  | t+1, z => (direct (z 0) (z 1)).trans (path t (fun i => z (i+1)))

/-- Scalar jet-register matrix: translate a polynomial along the chain with
truncation after each step (each translation reading twice as many jets as written). -/
def tau {K : Type*} [CommRing K] (m : ℕ) :
    (t : ℕ) → (ℕ → K) → Matrix (Fin m) (Fin (len m t)) K
  | 0, _ => (1 : Matrix (Fin m) (Fin m) K)
  | t+1, z =>
    tau m t (fun i => z (i+1)) * translateMat (len m t) (len m (t+1)) (z 1 - z 0)

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Groups_Group_Relations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial relations on matrices

We use entries of a matrix and of its inverse in polynomial equations. This file
introduces the convention `glEntries`, evaluation, and `GLRelations`. We include
an application to equations for schematic closures of subvarieties of GL.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]

lemma glEntries_map (φ : R →+* S) (g : GL n R) :
    glEntries (GeneralLinearGroup.map φ g) = φ ∘ glEntries g := by
  funext ⟨b, i, j⟩
  cases b <;> rfl

/-!
Let `s` give the complex points of a reduced closed subscheme in GL over ℚ,
with defining ideal thus `GLRelations ℚ s`. Then its schematic closure in GL
over ℤ has defining ideal `GLRelations ℤ s` — the contraction by
`comap_GLRelations`.
-/

end OAI.NumberTheory.Transcendence.Groups
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ ite_eq_right hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]

lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ ite_eq_right h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ ite_eq_right h)]
  exact localMean_const c

/-! Linearity lemmas in lambda style -/

lemma mean_add (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g := map_add _ f g

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Degree
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree for families of algebraic numbers

The tuples need not be finite so long as their range is, allowing for example
families of all coefficients of sparse polynomials.

In applications over subfields of ℂ one may find
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`
helps align `Algebra ℚ` instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {ι κ : Type*}

open IntermediateField

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}

lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl

lemma jointDegree_map {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : ι → K) :
    jointDegree (fun i ↦ f (x i)) = jointDegree x := by
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  change jointDegree (fun i ↦ g (x i)) = _
  rw [jointDegree_eq, jointField_map]
  exact ((jointField x).equivMap g).toLinearEquiv.finrank_eq.symm

lemma jointDegree_pos_iff : 0 < jointDegree x ↔ NumberField (jointField x) := by
  rw [jointDegree_eq]
  refine ⟨fun h ↦ ?_, fun _ ↦ Module.finrank_pos⟩
  exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)

lemma jointDegree_pos_iff_of_finite (hx : (Set.range x).Finite) :
    0 < jointDegree x ↔ ∀ i, IsAlgebraic ℚ (x i) := by
  rw [jointDegree_pos_iff]
  refine ⟨fun _ i ↦ ?_, fun h ↦ ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (jointRep x i)).algHom (jointField x).val
  · have := hx.to_subtype
    exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
      rintro _ ⟨i, rfl⟩
      exact (h i).isIntegral

variable [Algebra.IsAlgebraic ℚ K]

lemma jointDegree_pos (hx : (Set.range x).Finite) : 0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _

lemma numberField_jointField (hx : (Set.range x).Finite) : NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Logs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/-! ## Local estimates -/

section

variable {x y : K} {a b : ℝ}

lemma abv_add_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x + y) ≤ exp (v.arch (log 2) + a) := by
  unfold arch
  split
  · rw [exp_add, exp_log (by norm_num), two_mul]
    exact (v.abv.add_le ..).trans (add_le_add hx hy)
  · rename_i hv
    rw [zero_add]
    exact (v.isNonarchimedean hv x y).trans (max_le hx hy)

lemma abv_sum_le_of_card {s : Finset ι} {f : ι → K} (hb : s.card ≤ exp b)
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch b + a) := by
  unfold arch
  split
  · rw [exp_add]
    refine (v.abv.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (exp_pos _).le
  · rename_i hv
    rw [zero_add]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty, map_zero]
      exact (exp_pos _).le
    · exact ((v.isNonarchimedean hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

end

/-! ## Product formula and integrality -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma log_pair (a : K) :
    light (fun v ↦ log (v.abv a)) ∧ mean K (fun v ↦ log (v.abv a)) = 0 := by
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  have h : (fun v : Emb K ↦ log (v.abv a)) =
      (fun v ↦ log ((v.comap i).place.abv y)) := by
    funext v
    rw [place_abv]; rfl
  rw [h]
  have hf := Place.hasFiniteSupport_log y
  exact ⟨light_comp_place i _ hf, (mean_comp_place i _ hf).trans (Place.product_formula y)⟩

lemma light_log (x : K) : light (fun v ↦ log (v.abv x)) :=
  (log_pair x).1

lemma product_formula (x : K) : mean K (fun v ↦ log (v.abv x)) = 0 :=
  (log_pair x).2

end

/-! ## Local contributions -/

/-- Local log-sup (0 for the zero tuple). -/
def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))

/-- Local log-sup with 1 adjoined. -/
def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)

variable {x : ι → K}

lemma abv_le_exp_logs (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logs x) :=
  (le_ciSup (finiteRange_map hx v.abv).bddAbove i).trans (le_exp_log _)

/-- The log-sup is at most `a` as long as the family is nonzero and
`exp a` is an upper bound. -/
lemma logs_le (hne : x ≠ 0) {a : ℝ} (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logs x ≤ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨i⟩
  have hbd : BddAbove (Set.range (fun j ↦ v.abv (x j))) :=
    ⟨_, Set.forall_mem_range.mpr h⟩
  exact (log_le_iff_le_exp ((v.abv.pos hi).trans_le (le_ciSup hbd i))).mpr (ciSup_le h)

@[simp] lemma logs_zero : v.logs (0 : ι → K) = 0 := by
  cases isEmpty_or_nonempty ι <;> simp [logs]

lemma abv_le_exp_logsAff (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logsAff x) :=
  v.abv_le_exp_logs (finiteRange_option hx 1) (some i)

lemma logsAff_nonneg (hx : (Set.range x).Finite) : 0 ≤ v.logsAff x :=
  by simpa [logsAff] using v.abv_le_exp_logs (finiteRange_option hx 1) none

lemma logsAff_le {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logsAff x ≤ a := by
  refine v.logs_le (Function.ne_iff.mpr ⟨none, one_ne_zero⟩) ?_
  rintro (_ | i)
  · exact (map_one _).trans_le (one_le_exp_iff.mpr ha)
  · exact h i

@[simp] lemma logsAff_zero : v.logsAff (0 : ι → K) = 0 :=
  le_antisymm (v.logsAff_le le_rfl (by simp)) (v.logsAff_nonneg Set.finite_range_const)

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

section

variable [CharZero K] {x : ι → K}

lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dite_eq_left (And.intro hx h)]
  rfl

lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dite_eq_right hx]

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma projectiveHeight_map (f : F) (x : ι → K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx, projectiveHeight_junk]
    have hf : Function.Injective f := (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map, finiteRange_map_iff hf]
  let y i := f (x i)
  have hy : 0 < jointDegree y := (jointDegree_map f x).symm ▸ hx.2
  have := jointDegree_pos_iff.mp hx.2
  have := jointDegree_pos_iff.mp hy
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  have h : (jointField x).map g ≤ jointField y := (jointField_map g x).symm.le
  let i := (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1, projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)

end

/-! ## Mean logs -/

variable [CharZero K]

namespace Emb

variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}

lemma light_logs (hx : (Set.range x).Finite) : light (fun v ↦ v.logs x) := by
  have := numberField_jointField hx
  rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
  unfold logs
  exact light_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)

lemma light_logsAff (hx : (Set.range x).Finite) : light (fun v ↦ v.logsAff x) :=
  light_logs (finiteRange_option hx 1)

lemma mean_logs (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logs x) = projectiveHeight x := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  conv_lhs =>
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
    unfold logs
  exact mean_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)

lemma mean_logsAff (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logsAff x) = affineHeight x :=
  mean_logs (finiteRange_option hx 1)

lemma projectiveHeight_le (hx : (Set.range x).Finite) (hne : x ≠ 0)
    {f : Emb K → ℝ} (hf : light f)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    projectiveHeight x ≤ mean K f := by
  rw [← mean_logs hx]
  exact mean_mono (light_logs hx) hf fun v ↦ v.logs_le hne (h v)

lemma affineHeight_le (hx : (Set.range x).Finite)
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ mean K f := by
  rw [← mean_logsAff hx]
  exact mean_mono (light_logsAff hx) hf fun v ↦ v.logsAff_le (hn v) (h v)

lemma nonneg (hx : (Set.range x).Finite) : 0 ≤ projectiveHeight x := by
  rw [← mean_logs hx]
  by_cases h : x = 0
  · subst x
    simp
    exact (map_zero (mean K)).ge
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← product_formula (x i)]
    refine mean_mono (light_log _) (light_logs hx) fun v ↦ ?_
    exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.abv_le_exp_logs hx i)

end Emb

lemma projectiveHeight_nonneg (x : ι → K) : 0 ≤ projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  · have := jointDegree_pos_iff.mp hx.2
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl,
      projectiveHeight_map]
    exact Emb.nonneg (finiteRange_jointRep hx.1)
  · exact (projectiveHeight_junk hx).ge

lemma affineHeight_nonneg (x : ι → K) : 0 ≤ affineHeight x := projectiveHeight_nonneg _

lemma Emb.affineHeight_le' [Algebra.IsAlgebraic ℚ K] {x : ι → K}
    {f : Emb K → ℝ} (hf : Emb.light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ Emb.mean K f := by
  by_cases hx : (Set.range x).Finite
  · exact Emb.affineHeight_le hx hf hn h
  · rw [affineHeight, projectiveHeight_junk]
    · exact Emb.mean_nonneg hf hn
    · rw [Option.range_elim]
      exact fun h' ↦ hx (h'.1.subset (Set.subset_insert _ _))

/-! ## Local bounds and denominators -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)

@[simp] lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)

@[simp] lemma height_zero : height (0 : K) = 0 := affineHeight_zero

section Reindex

variable {x : ι → K} {y : κ → K}

lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j

lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h

lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)

end Reindex

/-! ## Arithmetic -/

namespace Emb

/-- A light nonnegative local error budget with a bound on its cost.
A convenience for writing height inequalities. -/
structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma mono (hf : Budget f a) (h : a ≤ b) : Budget f b :=
  ⟨hf.light, hf.nonneg, hf.cost.trans h⟩

lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩

lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost

end Budget

lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩

lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))

end Arithmetic

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Height
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height calculus for arithmetic matrices

The logarithmic affine height of *all* entries in a family, characterized
as the minimum budget cost for adelic entry bounds.
All logs are natural logs.

* `MatHeight a A` for a family of matrices, `SmallHeight` for one.
* `matHeight_iff`, `smallHeight_iff` via `affineHeight`.
* `MatHeight.mul`, `.list_prod`, `.msteps`, `.restrict` etc.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker

variable {K X Y m n p q ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- A simultaneous height bound. Defined via existence of an adelic budget.
Equivalent to a bound on `affineHeight` in the finite case. -/
def MatHeight (a : ℝ) (A : X → Matrix m n K) : Prop :=
  ∃ f : Emb K → ℝ, Budget f a ∧ ∀ v x i j, v.abv (A x i j) ≤ exp (f v)

/-- A height bound for a single matrix. -/
def SmallHeight (a : ℝ) (A : Matrix m n K) : Prop :=
  MatHeight a (fun _ : Unit => A)

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting an arc

* Galois covariance and height of `sandwich` and its cut version `square`.
* Estimates and transport support for `square`.

This uses the harmonic cost bound on height after polynomial operations
on power series: it is crucial not to lose a full factor of the degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix Groups MatrixApprox Arith Curves.Continuation
open scoped Kronecker MvPolynomialNorm

variable {ι J : Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq J] [Fintype J]
    {k c n a m d : ℕ} [NeZero n]
    {t : Transition ι} {h h' : Hol ι} {p : Poly ι J}

variable (R : Realization t h h' k c n a m)

omit [DecidableEq J] [Fintype J] in
lemma run_apply {S : Type} [CommRing S] [alg : Algebra ℤ S] (p : Poly ι J) (g : GL ι S) (i j) :
    run p g i j = MvPolynomial.aeval (glEntries g) (p i j) := by
  have h : alg = Ring.toIntAlgebra S := Subsingleton.elim _ _
  subst alg
  rfl

end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_QbarEmbedding
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Embeddings of algebraic extensions

Two ways of indexing embeddings of algebraic numbers are `qbar →+* ℂ` and `GQ`.
Here is the bridge `galOfEmbedding`.

`qbarEmbeddingEquiv` moves the codomain of embeddings between ℂ and qbar. Of
course all such moves are unique; on number fields the forward direction
agrees definitionally with `Exponential.toQbar`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Move the codomain from ℂ to qbar. -/
def qbarEmbeddingEquiv : (K →+* ℂ) ≃ (K →+* qbar) where
  toFun f := f.codRestrict qbar fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom f.toRatAlgHom)
  invFun f := (algebraMap qbar ℂ).comp f
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma coe_qbarEmbeddingEquiv (f : K →+* ℂ) (x) :
    (qbarEmbeddingEquiv K f x : ℂ) = f x := rfl

@[simp] lemma qbarEmbeddingEquiv_symm_apply (f : K →+* qbar) (x) :
    (qbarEmbeddingEquiv K).symm f x = (f x : ℂ) := rfl


/-- Embeddings of qbar as Galois elements. -/
def galOfEmbedding : (qbar →+* ℂ) ≃ GQ where
  toFun f := .ofBijective (qbarEmbeddingEquiv qbar f).toRatAlgHom (AlgHom.normal_bijective ..)
  invFun g := (algebraMap qbar ℂ).comp g.toAlgHom.toRingHom
  left_inv _ := rfl
  right_inv _ := AlgEquiv.ext fun _ => rfl

@[simp] lemma coe_galOfEmbedding (f : qbar →+* ℂ) (x) :
    (galOfEmbedding f x : ℂ) = f x := rfl

@[simp] lemma galOfEmbedding_symm_apply (g : GQ) (x) :
    galOfEmbedding.symm g x = (g x : ℂ) := rfl

@[simp] lemma galOfEmbedding_algebraMap : galOfEmbedding (algebraMap qbar ℂ) = 1 :=
  AlgEquiv.ext fun _ => rfl

@[simp] lemma galOfEmbedding_symm_one : galOfEmbedding.symm 1 = algebraMap qbar ℂ :=
  rfl

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic API for arcs

In particular a bound for embeddings of the bare arithmetic gate, by testing
on the trivial representation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix Groups MatrixApprox
open scoped MvPolynomialNorm

@[simp] lemma emb_one : emb 1 = algebraMap qbar ℂ := rfl

@[simp] lemma emb_galOfEmbedding (σ : qbar →+* ℂ) : emb (galOfEmbedding σ) = σ := rfl

@[simp] lemma galOfEmbedding_emb (σ : GQ) : galOfEmbedding (emb σ) = σ :=
  galOfEmbedding.apply_symm_apply _

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {J : Type} [Fintype J] [DecidableEq J]
variable {t t' : Transition ι} {h h' : Hol ι}
variable {k c c' n a d m : ℕ} [NeZero n]

omit [Fintype J] in
@[simp] lemma run_one {R : Type} [CommRing R] (g : GL ι R) :
    run (1 : Poly ι J) g = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Punctured lines and finite covers

We routinely work with restriction and base change; to avoid confusion between
maps on rings and points we use lowercase `a` etc. for ring elements, `p` for points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial

variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)

end Line

namespace Cover
variable {L : Line k}

variable (A : Cover L)

instance instIsScalarTowerPolynomialCarrier : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]

theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_OneForm
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holomorphic 1-forms on curves

We evaluate 1-forms on germs of holomorphic maps from ℂ. On a curve, evaluation
in a chart determines this data by the chain rule.

We also define the map from algebraic to holomorphic 1-forms.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open OneForm Analytic KaehlerDifferential

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (ι : k →+* ℂ)

section

attribute [local instance] OAI.NumberTheory.Transcendence.Curves.instModuleOneFormSolComplex
attribute [local instance] OAI.NumberTheory.Transcendence.Curves.instSMulOneFormSolComplex
attribute [local instance] OAI.NumberTheory.Transcendence.Curves.instModuleOneFormSolComplex_1
attribute [local instance] OAI.NumberTheory.Transcendence.Curves.instIsScalarTowerOneFormSolComplex
theorem oneForm_smul (a : A) (ω : Ω[A⁄k]) :
    oneForm ι (a • ω) = OneForm.mul _ (fun x => x.regAt_apply a) (oneForm ι ω) :=
  (oneFormDerivation ι).liftKaehlerDifferential.map_smul a ω

end

theorem oneForm_eval_D {p : ℂ → Sol ι A} {z : ℂ} (hp : HolAt p z) (a : A) :
    (oneForm ι (D k A a)).eval p z = deriv (fun t => p t a) z := by
  rw [oneForm_D, d_eval _ _ hp]
  rfl

theorem oneForm_eval_smul (a : A) (ω : Ω[A⁄k]) (p z) :
    (oneForm ι (a • ω)).eval p z = p z a * (oneForm ι ω).eval p z := by
  rw [oneForm_smul, OneForm.mul_eval]

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_PathDeriv
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.coe_ofCLE _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.coe_ofCLE_symm _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.coe_subtype _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.ofCLE_source _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.ofCLE_target _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.subtype_source _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.subtype_target _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_ofHomeomorph _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_ofHomeomorph_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_ofLE _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_ofLE_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_refl _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_restr _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_restr_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_toOpenPartialHomeomorph _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_toOpenPartialHomeomorph_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_trans _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_trans_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.left_inv _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.map_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.map_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.ofHomeomorph_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.ofHomeomorph_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.ofLE_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.ofLE_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.prod_apply _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.prod_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.prod_symm_apply _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.prod_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.refl_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.refl_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.refl_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.restr_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.restr_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.right_inv _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.symm_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.symm_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.symm_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.trans_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.trans_target _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_refl_cons _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.segPath_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_id _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_of_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_trans_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.trans_symm_trans _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Differentiating functions on path classes

Analytic continuation naturally lives on path classes (the universal cover).
Instead of topologizing a universal cover we use predicates about functions
on path classes directly.
-/

section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  {x y z : C}

variable {A B : Type*} {F : PathFn x A} {g : C → A} {γ : πpath x y}

open unitInterval

variable [Plots C]

namespace HasPathDerivAt

variable {F G : PathFn x ℂ} {ω η : (ℂ → C) → ℂ → ℂ}

protected theorem mul_const (h : HasPathDerivAt F γ ω) (c : ℂ) :
    HasPathDerivAt (fun _ δ => F δ * c) γ (fun p z => ω p z * c) := by
  simpa using h.mul (.const γ c)

protected theorem sum {ι : Type*} {F : ι → PathFn x ℂ} {ω : ι → (ℂ → C) → ℂ → ℂ}
    {s : Finset ι} (h : ∀ i ∈ s, HasPathDerivAt (F i) γ (ω i)) :
    HasPathDerivAt (fun _ δ => ∑ i ∈ s, F i δ) γ (fun p z => ∑ i ∈ s, ω i p z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .const ..
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

theorem branch {p : ℂ → C} {q : ∀ t, πpath x (p t)} {t : ℂ}
    (h : HasPathDerivAt F (q t) ω) (hp : HolAt p t) (hq : BranchAt p q t) :
    HasDerivAt (fun u => F (q u)) (ω p t) t := by
  obtain ⟨g, hg, d⟩ := h
  exact (d rfl hp).congr_of_eventuallyEq (hg.branch hq)

end HasPathDerivAt
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_TWordsCore
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Noncommutative series and truncated word algebras

Coordinates are indexed by words (lists) in an alphabet `α`. Multiplication uses
concatenation. There is a single type for both possibly infinite series `Words` and
series `TWords` truncated **after** length `n`; we package the cutoff as `b : Bound`.
No finiteness hypothesis on the alphabet here.

Scalar actions on coefficients lift to series. As with Pi types, avoid creating a
diamond on self-smul; e.g., don't install a scalar action of series on coefficients.

Function coercion takes coefficients, extended by zero on overly long words.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α R S T : Type*} {b c : Bound} {m n : ℕ}

namespace Series

variable {l : List α}

/-! ## Additive structure -/

instance instModule [AddCommMonoid R] [Semiring S] [Module S R] : Module S (Series R α b) :=
  Function.Injective.module S (M := BWord α b → R)
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    coeff_injective (fun _ _ => rfl)

instance instSMulCommClass [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (Series R α b) where
  smul_comm s t f := coeff_injective <| smul_comm s t f.coeff

/-! ## Splittings of words -/

/-! ## Multiplication -/

section
variable [Semiring R]

theorem W_long (hl : ¬ b.Allows l.length) : W l = (0 : Series R α b) := by
  classical
  ext q hq
  have hne : l ≠ q := by rintro rfl; contradiction
  simp [hne]

end

/-! ## Mapping coefficients -/

section
variable [Semiring R] [Semiring S] [Semiring T]

theorem map_smul_coeff (φ : R →+* S) (r : R) (f : Series R α b) :
    map φ (r • f) = φ r • map φ f := by ext; simp

end

/-! ## Truncation -/

variable [CommSemiring R]

theorem trunc_ext {f g : Series R α b}
    (h : ∀ n (hn : Bound.fin n ≤ b), trunc hn f = trunc hn g) : f = g := by
  ext l hl
  have hle := Bound.fin_le.mpr hl
  rw [← trunc_apply hle f (Bound.fin_allows.mpr le_rfl), h]
  exact trunc_apply _ _ le_rfl

/-- Assemble a series from compatible truncations. -/
def ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n) : Series R α b :=
  ofFn (fun w => f w.val.length (Bound.fin_le.mpr w.isLe) w.val)

theorem trunc_ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n)
    (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b),
      trunc g (f n h) = f m (g.trans h))
    (n : ℕ) (hn : Bound.fin n ≤ b) :
    trunc hn (ofTrunc f) = f n hn := by
  ext l hl
  have hle := Bound.fin_le.mpr hl
  rw [trunc_apply _ _ hl, get, dite_eq_left (hl.of_le hn)]
  change f l.length _ l = _
  rw [← hf _ _ hle hn]
  exact trunc_apply _ _ le_rfl

end Series

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_Holonomy
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.segPath_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_id _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_of_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_trans_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.trans_symm_trans _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated-integral holonomy

Using the differential equation we prove shuffle and concatenation formulas.
We also show how to reduce integrals to those in forms from a de Rham basis.
-/

section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {C α : Type*} [TopologicalSpace C] [Plots C] {x y z : C}

variable [IsAnalyticCurve C]

/-! ## Shuffle -/

variable {b : Bound} (ω : α → OneForm C)

theorem holonomy_deriv_cons (γ : πpath x y)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => holonomy b ω δ (a :: l)) γ
      (fun p z => (ω a).eval p z * holonomy b ω γ l) := by
  simp_rw [holonomy_apply _ _ hl,
    holonomy_apply _ _ (hl.mono (Nat.le_succ l.length))]
  exact iteratedIntegral_deriv_cons ..

/-! ## Concatenation -/

theorem holonomy_mul_deriv_cons (γ : πpath x y) (R : Series ℂ α b)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => (holonomy b ω δ * R) (a :: l)) γ
      (fun p z => (ω a).eval p z * (holonomy b ω γ * R) l) := by
  simp only [Series.mul_apply _ _ hl, Series.mul_apply _ _ (hl.mono (Nat.le_succ l.length)),
    Series.sum_splits_cons, holonomy_nil, one_mul, Finset.mul_sum, ← mul_assoc]
  refine ((HasPathDerivAt.const γ _).add (HasPathDerivAt.sum
    (ω := fun i p z => ((ω a).eval p z * holonomy b ω γ i.1) * R i.2) ?_)).congr ?_
  · intro i hi
    refine (holonomy_deriv_cons ω γ a i.1 ?_).mul_const _
    have := Series.split_lengths hi
    exact hl.mono (by simp only [List.length_cons]; omega)
  · intro _ _ _ _
    rw [zero_add]

/-- Uniqueness for the holonomy differential equation, with arbitrary initial value. -/
theorem holonomy_unique
    (F : PathFn x (Series ℂ α b))
    (hnil : ∀ ⦃y⦄ (γ : πpath x y), F γ [] = F (.refl x) [])
    (h : ∀ ⦃y⦄ (γ : πpath x y) a l, b.Allows (a :: l).length →
      HasPathDerivAt (fun _ δ => F δ (a :: l)) γ (fun p z => (ω a).eval p z * F γ l))
    (γ : πpath x y) :
    F γ = holonomy b ω γ * F (.refl x) := by
  ext l hl
  induction l generalizing y with
  | nil => simpa using hnil γ
  | cons a l ih =>
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, h γ a l hl, (holonomy_mul_deriv_cons ω γ _ a l hl).congr
        (fun _ _ _ _ => by rw [ih γ (hl.mono (Nat.le_succ l.length))])⟩

theorem holonomy_trans (b : Bound) (ω : α → OneForm C)
    (γ : πpath x y) (δ : πpath y z) :
    holonomy b ω (γ.trans δ) = holonomy b ω δ * holonomy b ω γ := by
  simpa using holonomy_unique ω (fun _ p => holonomy b ω (γ.trans p))
    (fun _ _ => by simp) (fun _ _ _ _ hl => (holonomy_deriv_cons ω _ _ _ hl).along) δ

theorem holonomy_isUnit (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    IsUnit (holonomy b ω γ) := by
  exact ⟨⟨holonomy b ω γ, holonomy b ω γ.symm, by rw [← holonomy_trans]; simp,
    by rw [← holonomy_trans]; simp⟩, rfl⟩

/-! ## Integration by parts -/

open OneForm (d mul)

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Algebra
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular forms on affine curves, and their classes

* Calculus of regular differentials `omegaMap` etc for maps of curves
* Pullback of classes `HdR.map` and change of field `HdR.isBaseChange`
* Stability of `SmoothCurve` under étale extensions and base change
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

variable (k A B) in
lemma SmoothCurve.of_etale [SmoothCurve k A] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Etale A B] : SmoothCurve k B := by
  let := Algebra.Smooth.comp k A B
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquivOfFormallyEtale k A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl

instance instSmoothCurvePolynomial (k : Type*) [Field k] : SmoothCurve k (Polynomial k) where
  rankAtStalk := by
    rw [Module.rankAtStalk_eq_of_equiv (polynomialEquiv k),
      Module.rankAtStalk_self]

section Line
variable {k : Type} [Field k]

instance instSmoothCurveR (L : Line k) : SmoothCurve k L.R := by
  let : Algebra.Etale (Polynomial k) L.R :=
    Algebra.Etale.of_isLocalizationAway L.d
  exact SmoothCurve.of_etale k (Polynomial k) _

instance instSmoothCurveCarrier {L : Line k} (A : Cover L) : SmoothCurve k A :=
  SmoothCurve.of_etale k L.R A

end Line

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_ComparisonSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Words of regular forms; first comparison

Defines `regularWord` for an ordered list of regular forms and a homotopy
class of paths between two complex points, first listed form integrated last.
Provides length-one, multilinearity, and functoriality APIs.

`Perfect` specifies first comparison (de Rham's theorem for affine curves):
over any subfield of the complex numbers, integration identifies complexified
differentials modulo exact with all additive characters on the fundamental group,
assuming analytically connected.
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}

/-- First comparison specification. -/
class Perfect : Prop where
  equiv_exists {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      [Algebra k ℂ] [ConnectedSpace (Sol (algebraMap k ℂ) A)] (x : Sol (algebraMap k ℂ) A) :
    ∃ e : ℂ ⊗[k] HdR k A ≃ₗ[ℂ] LoopChar x,
      ∀ w γ, e (1 ⊗ₜ[k] classOf k A w) γ = regularWord γ [w]

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_TWordsBasis
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word basis, universal property, filtration and substitution

For finite alphabets, `Series.eval` is the universal property of the finite
truncations. In the infinite length case, homomorphisms taking letters
to the augmentation ideal are automatically filtration-continuous
(since we only have finitely many letters). We deduce an extensionality
lemma and construct substitution.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β γ R S T : Type*} {b c d : Bound} {l : List α} {m n : ℕ}

def Word.equiv : Word α n ≃ (Σ i : Fin (n+1), List.Vector α i.val) where
  toFun w := ⟨⟨w.val.length, Nat.lt_succ_iff.mpr w.isLe⟩, w.val, rfl⟩
  invFun
    | ⟨i, v⟩ => ⟨v.val, by rw [v.property]; exact Nat.lt_succ_iff.mp i.isLt⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_,_⟩, l, h⟩
    cases h
    rfl

instance instFintypeWordOfFinite [Finite α] : Fintype (Word α n) := by
  letI := Fintype.ofFinite α
  exact Fintype.ofEquiv _ Word.equiv.symm

namespace Series

instance instFintypeTWordsOfFinite [Finite α] [Finite R] : Fintype (TWords R α n) := by
  classical
  letI := Fintype.ofFinite R
  exact Fintype.ofEquiv _ coeffEquiv.symm

section
variable (S) [Semiring S] [AddCommMonoid R] [Module S R]

def coeffEquivₗ : Series R α b ≃ₗ[S] (BWord α b → R) where
  __ := coeffEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coeffEquivₗ_apply (f : Series R α b) : coeffEquivₗ S f = f.coeff := rfl

@[simp] theorem coeffEquivₗ_symm_apply (f : BWord α b → R) :
    (coeffEquivₗ S).symm f = ofFn f := rfl

def coeffₗ (l : List α) : Series R α b →ₗ[S] R where
  toFun f := f l
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..

@[simp] theorem coeffₗ_apply (l : List α) (f : Series R α b) : coeffₗ S l f = f l := rfl

instance instFiniteTWordsOfFinite [Finite α] [Module.Finite S R] : Module.Finite S (TWords R α n) :=
  Module.Finite.equiv (coeffEquivₗ S).symm

end

theorem W_of_length_gt [Semiring R] (hl : n < l.length) :
    W l = (0 : TWords R α n) := W_long (by simpa using hl)

theorem apply_of_length_gt [Zero R] (f : TWords R α n) (hl : n < l.length) :
    f l = 0 := apply_long _ (by simpa using hl)

section
variable [Semiring R] [Finite α]

/-- Basis of words. -/
def basis (R α : Type*) [Semiring R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  Module.Basis.ofEquivFun (coeffEquivₗ R)

@[simp] theorem basis_repr (f : TWords R α n) (w : Word α n) :
    (basis R α n).repr f w = f w := by
  simp [basis, Module.Basis.ofEquivFun_repr_apply]

@[simp] theorem basis_equivFun :
    (basis R α n).equivFun = coeffEquivₗ R := Module.Basis.equivFun_ofEquivFun _

@[simp] theorem basis_apply (w : Word α n) :
    basis R α n w = W w := by
  classical
  apply (basis R α n).ext_elem
  intro q
  rw [Module.Basis.repr_self_apply, basis_repr, W_apply]
  simp [BWord.ext_iff]

theorem sum_W (f : TWords R α n) :
    ∑ w : Word α n, f w • W w = f := by
  simpa using (basis R α n).sum_repr f

@[elab_as_elim]
theorem induction {P : TWords R α n → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (word : ∀ (l : List α), l.length ≤ n → P (W l))
    (f : TWords R α n) : P f := by
  rw [← sum_W f]
  exact Finset.sum_induction _ _ add zero (fun w _ => smul _ _ (word _ w.isLe))

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- Specify a linear map via the finite word basis. -/
def constr (x : Word α n → M) : TWords R α n →ₗ[R] M :=
  (basis R α n).constr ℕ x

@[simp] theorem constr_W (x : Word α n → M) (hl : l.length ≤ n) :
    (constr x : TWords R α n →ₗ[R] M) (W l) = x ⟨l, hl⟩ := by
  simpa [constr] using (basis R α n).constr_basis ℕ x ⟨l, hl⟩

end

section
variable [CommSemiring R] [Finite α] [Semiring S] [Algebra R S]

variable (x : α → S) (hx : ∀ (l : List α), n < l.length → (l.map x).prod = 0)
include hx

theorem eval_aux (l : List α) :
    constr (fun w => (w.val.map x).prod) (W l : TWords R α n) = (l.map x).prod := by
  by_cases h : l.length ≤ n
  · rw [constr_W _ h]
  · rw [W_of_length_gt (Nat.lt_of_not_ge h), map_zero, hx _ (Nat.lt_of_not_ge h)]

/-- Universal property of the truncated algebra. -/
def eval : TWords R α n →ₐ[R] S :=
  .ofLinearMap (constr (fun w => (w.val.map x).prod))
    (by rw [← W_nil, eval_aux x hx]; rfl)
    (by
      intro f g
      induction f using Series.induction with
      | zero => simp
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | smul _ _ i => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, i]
      | word l _ =>
        induction g using Series.induction with
        | zero => simp
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | smul _ _ i => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, i]
        | word _ _ => simp only [W_mul_W, eval_aux x hx, List.map_append, List.prod_append])

@[simp] theorem eval_W (l : List α) :
    eval x hx (W l : TWords R α n) = (l.map x).prod := eval_aux x hx l

@[simp] theorem eval_X (a : α) :
    eval x hx (X a : TWords R α n) = x a := by simp [X]

end

/-! ## Filtration by word length -/

/-- All terms of length less than n vanish. -/
def OrderGE [Zero R] (f : Series R α b) (n : ℕ) : Prop :=
  ∀ l : List α, l.length < n → f l = 0

section
variable [Zero R] {f : Series R α b}

@[simp] theorem orderGE_zero (f : Series R α b) : f.OrderGE 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem OrderGE.mono (hf : f.OrderGE n) (hm : m ≤ n) : f.OrderGE m :=
  fun l hl => hf l (hl.trans_le hm)

@[simp] theorem OrderGE.zero (n : ℕ) : (0 : Series R α b).OrderGE n :=
  fun _ _ => zero_apply _

theorem OrderGE.eq_zero (hf : f.OrderGE n) (h : ¬ b.Allows n) : f = 0 :=
  ext fun l hl => by rw [hf l (lt_of_not_ge (fun hle => h (hl.mono hle))), zero_apply]

@[simp] theorem orderGE_succ_iff (f : TWords R α n) : f.OrderGE (n+1) ↔ f = 0 :=
  ⟨fun h => h.eq_zero (by simp), by rintro rfl; simp⟩

theorem orderGE_one_nil : f.OrderGE 1 ↔ f [] = 0 := by
  simp [OrderGE]

end

@[simp] theorem orderGE_one [CommSemiring R] {f : Series R α b} :
    f.OrderGE 1 ↔ aug f = 0 := orderGE_one_nil

namespace OrderGE

variable {f g : Series R α b}

theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Series R α b}
    (h : ∀ i ∈ s, (f i).OrderGE n) : (∑ i ∈ s, f i).OrderGE n := by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl

variable [Semiring R]

theorem mul (hf : f.OrderGE m) (hg : g.OrderGE n) :
    (f*g).OrderGE (m+n) := by
  intro l hl
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hm : p.1.length < m
    · rw [hf _ hm, zero_mul]
    · rw [hg _ (by have := split_lengths hp; omega), mul_zero]
  · exact apply_long _ h

theorem mul_left (hg : g.OrderGE n) (f : Series R α b) :
    (f*g).OrderGE n := by simpa using (orderGE_zero f).mul hg

theorem pow (hf : f.OrderGE m) (n : ℕ) : (f^n).OrderGE (m*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hf

end OrderGE

section
variable [Semiring R]

@[simp] theorem orderGE_W (l : List α) : (W l : Series R α b).OrderGE l.length := by
  classical
  intro q hq
  have : l ≠ q := by rintro rfl; exact lt_irrefl _ hq
  simp [this]

end

section
variable [CommSemiring R]

theorem orderGE_pow {f : Series R α b} (hf : aug f = 0) (n : ℕ) :
    (f^n).OrderGE n := by simpa using (orderGE_one.mpr hf).pow n

theorem pow_eq_zero {f : TWords R α n} (hf : aug f = 0) :
    f^(n+1) = 0 := (orderGE_succ_iff _).mp (orderGE_pow hf _)

theorem orderGE_prod {x : β → Series R α b} (hx : ∀ i, aug (x i) = 0) (l : List β) :
    (l.map x).prod.OrderGE l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (orderGE_one.mpr (hx i)).mul ih

theorem prod_eq_zero {x : β → TWords R α n} (hx : ∀ i, aug (x i) = 0)
    (l : List β) (hl : n < l.length) : (l.map x).prod = 0 :=
  (orderGE_prod hx l).eq_zero (by simpa)

end

/-! ## Splitting off a first letter -/

section
variable [Semiring R] [DecidableEq α]

theorem X_mul_apply_cons (a a' : α) (f : Series R α b)
    (hl : b.Allows (a' :: l).length) :
    (X a * f : Series R α b) (a' :: l) = if a = a' then f l else 0 := by
  have hb : b.Allows 1 := hl.mono (by simp)
  rw [mul_apply _ _ hl, sum_splits_cons, X_apply_nil, zero_mul, zero_add]
  rw [Finset.sum_eq_single_of_mem ([],l) (by simp)]
  · by_cases ha : a = a' <;> simp [ha, hb]
  · rintro ⟨_|_, q⟩ hp hne
    · simp at hp; subst q; contradiction
    · simp

end

section
variable [CommSemiring R]

/-- Remove a first letter. -/
def tail (a : α) : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => f (a :: l))
  map_add' _ _ := by ext _ h; simp [h]
  map_smul' _ _ := by ext _ h; simp [h]

@[simp] theorem tail_apply (a : α) (f : Series R α b) (l : List α) :
    tail a f l = f (a :: l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => f (a :: l)) h
  · rw [apply_long _ h, apply_long _ (fun h' => h (h'.mono (by simp)))]

theorem OrderGE.tail {f : Series R α b} (hf : f.OrderGE (n+1)) (a : α) :
    (tail a f).OrderGE n := fun l hl => by rw [tail_apply, hf _ (by simpa)]

theorem split_tail [Fintype α] (f : Series R α b) :
    const (aug f) + ∑ a : α, X a * tail a f = f := by
  classical
  ext l hl
  cases l with
  | nil => simp [aug_apply]
  | cons _ _ => simp [X_mul_apply_cons _ _ _ hl]

end

/-! ## Automatic continuity and extensionality -/

section
variable [CommSemiring R] [CommSemiring S] [Finite α]

theorem OrderGE.hom (φ : Series R α b →+* Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := by
  let := Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz : aug f = 0 := hf [] (by simp)
    rw [← split_tail f, hz, const_zero, zero_add, map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul, Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))

theorem ring_ext_aug {φ ψ : Series R α b →+* Series S β c}
    (hC : ∀ r, φ (const r) = ψ (const r)) (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ := by
  let := Fintype.ofFinite α
  suffices hm : ∀ n (f : Series R α b) (l : List β), l.length < n → φ f l = ψ f l from
    RingHom.ext fun f => ext fun l _ => hm _ f l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f l hl
    by_cases hc : c.Allows l.length
    · rw [← split_tail f, map_add, map_add, hC, map_sum, map_sum, add_apply, add_apply,
          sum_apply, sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ← hX, mul_apply _ _ hc, mul_apply _ _ hc]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp0 : p.1 = []
      · rw [hp0, ← aug_apply, h, zero_mul, zero_mul]
      · have : p.2.length < n := by
          have hne : 0 < p.1.length := Nat.pos_of_ne_zero (by simpa)
          have := split_lengths hp
          omega
        rw [ih _ _ this]
    · rw [apply_long _ hc, apply_long _ hc]

variable [Algebra R S]

omit [Finite α] in
theorem alg_const (φ : Series R α b →ₐ[R] Series S β c) (r : R) :
    φ (const r) = const (algebraMap R S r) :=
  φ.commutes r

theorem alg_ext_aug {φ ψ : Series R α b →ₐ[R] Series S β c}
    (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ :=
  AlgHom.coe_ringHom_injective <|
    ring_ext_aug (fun r => (alg_const φ r).trans (alg_const ψ r).symm) hX h

theorem OrderGE.alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := hf.hom φ.toRingHom hx

theorem aug_alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0) (f : Series R α b) :
    aug (φ f) = algebraMap R S (aug f) := by
  let := Fintype.ofFinite α
  have hc (s : S) : aug (const s : Series S β c) = s := const_apply_nil _
  conv_lhs => rw [← split_tail f]
  simp [hx, alg_const, hc]

end

/-! ## Substitution -/

section
variable [CommSemiring R] [Semiring S] [Algebra R S]
variable (f : ∀ n, Bound.fin n ≤ b → S →ₐ[R] TWords R α n)
  (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b) (s : S),
    trunc g (f n h s) = f m (g.trans h) s)
include hf

/-- Assemble an algebra homomorphism from compatible truncations. -/
def ofTruncAlg : S →ₐ[R] Series R α b where
  toFun s := ofTrunc (fun n h => f n h s)
  map_zero' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_zero, map_zero])
  map_one' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_one, map_one])
  map_add' s t := trunc_ext (by
    intro n h
    rw [map_add, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_add] <;>
      exact fun _ _ _ _ => hf ..)
  map_mul' s t := trunc_ext (by
    intro n h
    rw [map_mul, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_mul] <;>
      exact fun _ _ _ _ => hf ..)
  commutes' r := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), AlgHom.commutes, AlgHom.commutes])

theorem trunc_ofTruncAlg (n : ℕ) (h : Bound.fin n ≤ b) (s : S) :
    trunc h (ofTruncAlg f hf s) = f n h s :=
  trunc_ofTrunc (fun n h => f n h s) (fun _ _ _ _ => hf ..) n h

end

section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx

/-- Simultaneous substitution of series with zero augmentation for letters. -/
def subst : Series R α b →ₐ[R] Series R β b :=
  ofTruncAlg
    (fun n h => (eval (fun i => trunc h (x i)) (prod_eq_zero (by simp [hx]))).comp (trunc h))
    (by
      intro m n g h f
      rw [← AlgHom.comp_apply]
      apply DFunLike.congr_fun
      apply alg_ext_aug
      · simp
      · simp [hx])

@[simp] theorem subst_X (i : α) : subst x hx (X i) = x i := by
  refine trunc_ext fun n h => ?_
  rw [subst, trunc_ofTruncAlg, AlgHom.comp_apply, trunc_X, eval_X]

@[simp] theorem aug_subst (f : Series R α b) : aug (subst x hx f) = aug f :=
  aug_alg _ (by simp [hx]) _

@[simp] theorem subst_const (r : R) : subst x hx (const r) = const r := alg_const _ _

@[simp] theorem subst_W (l : List α) : subst x hx (W l) = (l.map x).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [W_cons, map_mul, subst_X, ih, List.map_cons, List.prod_cons]

theorem OrderGE.subst {f : Series R α b} (hf : f.OrderGE n) :
    (subst x hx f).OrderGE n := hf.alg _ (by simp [hx])

theorem subst_subst [Finite β] (y : β → Series R γ b) (hy : ∀ i, aug (y i) = 0)
    (f : Series R α b) :
    subst y hy (subst x hx f) = subst (fun i => subst y hy (x i)) (by simp [hx]) f := by
  rw [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]

omit hx in
@[simp] theorem subst_id (f : Series R α b) :
    subst X aug_X f = f :=
  DFunLike.congr_fun (g := AlgHom.id R _) (alg_ext_aug (by simp) (by simp)) f

end

/-! ## Units -/

variable [CommRing R]

theorem geom {f : TWords R α n} (hf : aug f = 1) :
    let g := ∑ i ∈ Finset.range (n+1), (1 - f)^i
    f * g = 1 ∧ g * f = 1 := by
  have hz : (1-f)^(n+1) = 0 := pow_eq_zero (by simp [hf])
  constructor
  · simpa [hz] using mul_neg_geom_sum (1-f) (n+1)
  · simpa [hz] using geom_sum_mul_neg (1-f) (n+1)

theorem unit_fin {f : TWords R α n} (hf : aug f = 1) : IsUnit f :=
  isUnit_iff_exists.mpr ⟨_, geom hf⟩

theorem isUnit_of_aug_one {f : Series R α b} (hf : aug f = 1) : IsUnit f := by
  let g := ofTrunc (fun _ h => Ring.inverse (trunc h f))
  have hu (n) (h : Bound.fin n ≤ b) : IsUnit (trunc h f) := unit_fin (by simp [hf])
  have hg (n) (h : Bound.fin n ≤ b) : trunc h g = Ring.inverse (trunc h f) :=
    trunc_ofTrunc _ (fun _ _ _ _ => by rw [map_ring_inverse _ (hu ..), trunc_trunc]) n h
  refine isUnit_iff_exists.mpr ⟨g, trunc_ext fun n h => ?_, trunc_ext fun n h => ?_⟩
  · rw [map_mul, map_one, hg, Ring.mul_inverse_cancel _ (hu n h)]
  · rw [map_mul, map_one, hg, Ring.inverse_mul_cancel _ (hu n h)]

theorem isUnit_iff {f : Series R α b} : IsUnit f ↔ IsUnit (aug f) := by
  refine ⟨fun h => h.map aug, ?_⟩
  rintro ⟨u, hu⟩
  have h : aug (C (↑(u⁻¹ : Rˣ) : R) * f) = 1 := by
    rw [map_mul, ← hu]
    rw [show aug (C (↑(u⁻¹ : Rˣ) : R) : Series R α b) = _ from const_apply_nil _]
    exact Units.inv_mul u
  simpa [← mul_assoc, ← map_mul] using
    (u.isUnit.map C).mul (isUnit_of_aug_one h)

theorem inverse_eq_sum {f : TWords R α n} (hf : aug f = 1) :
    Ring.inverse f = ∑ i ∈ Finset.range (n+1), (1-f)^i :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (isUnit_of_aug_one hf)) (geom hf).1

@[simp] theorem aug_inverse (f : Series R α b) :
    aug (Ring.inverse f) = Ring.inverse (aug f) := by
  by_cases h : IsUnit f
  · exact map_ring_inverse _ h
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt isUnit_iff.mpr h), map_zero]

@[simp] theorem trunc_inverse (h : c ≤ b) (f : Series R α b) :
    trunc h (Ring.inverse f) = Ring.inverse (trunc h f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (trunc h f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

@[simp] theorem subst_inverse [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (f : Series R α b) :
    subst x hx (Ring.inverse f) = Ring.inverse (subst x hx f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (subst x hx f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

/-- Group of series with augmentation one. -/
def principal (R α : Type*) [CommRing R] (b : Bound) : Submonoid (Series R α b) where
  carrier := {f | aug f = 1}
  one_mem' := map_one aug
  mul_mem' := by simp +contextual

@[simp] theorem mem_principal {f : Series R α b} :
    f ∈ principal R α b ↔ aug f = 1 := Iff.rfl

@[simp] theorem aug_principal (f : principal R α b) : aug (f : Series R α b) = 1 := f.property

instance instGroupSubtypeMemSubmonoidPrincipal : Group (principal R α b) where
  inv f := ⟨Ring.inverse f.val, by simp [Ring.inverse_one]⟩
  inv_mul_cancel f := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_of_aug_one f.property))

@[simp] theorem coe_principal_inv (f : principal R α b) :
    ((f⁻¹ : principal R α b) : Series R α b) = Ring.inverse f.val := rfl

end Series

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_PathBasis
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free bases for path torsors; Betti paths

`PathBasis C α` gives a concrete multiplicative trivialization of all
path homotopy classes on `C` by a free group. It amounts to picking free
generators at one basepoint, plus paths to all other points (the space
is typically nonempty).

Given a basis we model all truncated Betti path torsors (linearized
path classes modulo the (n+1)-st power of the augmentation ideal) by
a **single** module `TWords R α n`, with path classes mapping in via
the Magnus expansion. We give some universal properties in this file.
Always multiply in **reverse chronological** order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient Series

/-- A free basis for the fundamental groupoid. -/
@[ext]
structure PathBasis (C : Type*) [TopologicalSpace C] (α : Type*) where
  equiv {x y : C} : πpath x y ≃ FreeGroup α
  equiv_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    equiv (p.trans q) = equiv q * equiv p

attribute [simp] PathBasis.equiv_trans

variable {C D α β R S : Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z : C} {n : ℕ}

namespace PathBasis

variable (b : PathBasis C α)

@[simp] theorem equiv_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.equiv (p.cast hx hy) = b.equiv p := by subst u v; simp

/-- The identification on loops. -/
def loops (x : C) : FundamentalGroup C x ≃* FreeGroup α where
  __ := b.equiv
  map_mul' p q := b.equiv_trans q p

@[simp] theorem equiv_refl (x : C) : b.equiv (refl x) = 1 := map_one (b.loops x)

@[simp] theorem equiv_symm (p : πpath x y) :
    b.equiv p.symm = (b.equiv p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← equiv_trans, trans_symm, equiv_refl])

/-- Reference path. -/
def refPath (x y : C) : πpath x y := b.equiv.symm 1

@[simp] theorem equiv_refPath (x y : C) : b.equiv (b.refPath x y) = 1 :=
  b.equiv.apply_symm_apply _

@[simp] theorem refPath_self (x : C) : b.refPath x x = refl x :=
  b.equiv.injective (by simp)

@[simp] theorem refPath_symm (x y : C) : (b.refPath x y).symm = b.refPath y x :=
  b.equiv.injective (by simp)

@[simp] theorem refPath_trans (x y z : C) :
    (b.refPath x y).trans (b.refPath y z) = b.refPath x z :=
  b.equiv.injective (by simp)

include b in
theorem joined (x y : C) : Joined x y := by
  obtain ⟨p, _⟩ := mk_surjective (b.refPath x y)
  exact ⟨p⟩

/-- Generating loops. -/
def gen (x : C) (i : α) : πpath x x := b.equiv.symm (FreeGroup.of i)

@[simp] theorem equiv_gen (x : C) (i : α) :
    b.equiv (b.gen x i) = FreeGroup.of i := b.equiv.apply_symm_apply _

/-- Two representations of the fundamental group are equal if they
agree on generators. -/
theorem hom_ext {M : Type*} [Monoid M] {f g : FundamentalGroup C x →* M}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  let e := (b.loops x).symm
  have he : f.comp e.toMonoidHom = g.comp e.toMonoidHom := FreeGroup.ext_hom _ _ h
  exact MonoidHom.ext fun p => by
    obtain ⟨q, rfl⟩ := e.surjective p
    exact DFunLike.congr_fun he q

end PathBasis

/-! ## Multiplicative series indexed by paths -/

/-- A representation of path classes by truncated series with
constant term one, e.g. a generating series of iterated integrals. -/
@[ext]
structure PathSeries (C : Type*) [TopologicalSpace C] (R : Type*) [CommRing R]
    (β : Type*) (n : ℕ) where
  app {x y : C} : πpath x y → TWords R β n
  aug_app {x y : C} (p : πpath x y) : aug (app p) = 1
  app_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    app (p.trans q) = app q * app p

attribute [simp] PathSeries.app_trans PathSeries.aug_app

namespace PathSeries

variable [CommRing R] (s : PathSeries C R β n)

@[simp] theorem app_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    s.app (p.cast hx hy) = s.app p := by subst u v; simp

theorem isUnit_app (p : πpath x y) : IsUnit (s.app p) := isUnit_of_aug_one (s.aug_app p)

@[simp] theorem app_refl (x : C) : s.app (refl x) = 1 :=
  (s.isUnit_app (refl x)).mul_left_cancel (by rw [← app_trans, refl_trans, mul_one])

@[simp] theorem app_symm (p : πpath x y) :
    s.app p.symm = Ring.inverse (s.app p) :=
  (s.isUnit_app p).mul_left_cancel (by
    rw [Ring.mul_inverse_cancel _ (s.isUnit_app p), ← app_trans]
    simp)

def loopHom (x : C) : FundamentalGroup C x →* TWords R β n where
  toFun := s.app
  map_one' := s.app_refl x
  map_mul' p q := s.app_trans q p

/-- Pull back a series along a continuous map. -/
def pull (f : C(D,C)) : PathSeries D R β n where
  app p := s.app (p.map f)
  aug_app := by simp
  app_trans := by simp

@[simp] theorem pull_app (f : C(D,C)) {x y : D} (p : πpath x y) :
    (s.pull f).app p = s.app (p.map f) := rfl

end PathSeries

/-! ## Magnus expansion and Betti paths -/

namespace Series

variable [CommRing R] {d : Bound}

/-- Magnus representation, with values in the principal units. -/
def magnusPrincipal (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* principal R α d :=
  FreeGroup.lift (fun i => ⟨1 + X i, by simp⟩)

/-- Magnus expansion: `gᵢ ↦ 1 + Xᵢ`. -/
def magnus (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* Series R α d :=
  (principal R α d).subtype.comp (magnusPrincipal R d)

@[simp] theorem aug_magnus (g : FreeGroup α) :
    aug (magnus R d g) = 1 := aug_principal (magnusPrincipal R d g)

@[simp] theorem magnus_of (i : α) :
    magnus R d (FreeGroup.of i) = 1 + X i := by
  simp [magnus, magnusPrincipal]

@[simp] theorem trunc_magnus {c : Bound} (h : c ≤ d) (g : FreeGroup α) :
    trunc h (magnus R d g) = magnus R c g :=
  DFunLike.congr_fun (f := (trunc h).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g

@[simp] theorem map_magnus [CommRing S] (φ : R →+* S) (g : FreeGroup α) :
    map φ (magnus R d g) = magnus S d g :=
  DFunLike.congr_fun (f := (map φ).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g

end Series

namespace PathBasis

variable (b : PathBasis C α)

/-- Class of a Betti path, linearized and truncated, in coordinates. -/
def betti (R : Type*) [CommRing R] (n : ℕ) (p : πpath x y) : TWords R α n :=
  magnus R _ (b.equiv p)

variable [CommRing R]

@[simp] theorem betti_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.betti R n (p.cast hx hy) = b.betti R n p := by subst u v; simp

@[simp] theorem aug_betti (p : πpath x y) : aug (b.betti R n p) = 1 := aug_magnus _

@[simp] theorem betti_nil (p : πpath x y) : b.betti R n p [] = 1 :=
  (b.aug_betti (R := R) (n := n) p)

@[simp] theorem betti_refl (x : C) : b.betti R n (refl x) = 1 := by simp [betti]

@[simp] theorem betti_refPath (x y : C) : b.betti R n (b.refPath x y) = 1 := by simp [betti]

@[simp] theorem betti_gen (x : C) (i : α) : b.betti R n (b.gen x i) = 1 + X i := by simp [betti]

@[simp] theorem betti_trans (p : πpath x y) (q : πpath y z) :
    b.betti R n (p.trans q) = b.betti R n q * b.betti R n p := by simp [betti]

@[simp] theorem map_betti [CommRing S] (φ : R →+* S) (p : πpath x y) :
    Series.map φ (b.betti R n p) = b.betti S n p := map_magnus φ _

@[simp] theorem trunc_betti {m : ℕ} (h : Bound.fin m ≤ .fin n) (p : πpath x y) :
    trunc h (b.betti R n p) = b.betti R m p := trunc_magnus h _

def bettiSeries (R : Type*) [CommRing R] (n : ℕ) : PathSeries C R α n where
  app := b.betti R n
  aug_app := b.aug_betti
  app_trans := b.betti_trans

@[simp] theorem bettiSeries_app (p : πpath x y) :
    (b.bettiSeries R n).app p = b.betti R n p := rfl

theorem isUnit_betti (p : πpath x y) : IsUnit (b.betti R n p) :=
  isUnit_of_aug_one (b.aug_betti p)

@[simp] theorem betti_symm (p : πpath x y) :
    b.betti R n p.symm = Ring.inverse (b.betti R n p) :=
  (b.bettiSeries R n).app_symm p

variable [Finite α]

/-- Betti paths span, for any fixed endpoints. -/
@[elab_as_elim]
theorem betti_induction (x y : C) ⦃R : Type*⦄ [CommRing R] {n : ℕ}
    {P : TWords R α n → Prop}
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (path : ∀ p : πpath x y, P (b.betti R n p))
    (f : TWords R α n) : P f := by
  refine Series.induction ?_ add smul ?_ f
  · simpa using smul 0 _ (path (b.refPath x y))
  · intro l hl
    clear hl
    suffices h : ∀ p : πpath x y, P (b.betti R n p * W l) by
      simpa using h (b.refPath x y)
    induction l with
    | nil => simpa
    | cons i l ih =>
      intro p
      have h := add _ _ (ih ((b.gen x i).trans p)) (smul (-1) _ (ih p))
      rw [betti_trans, betti_gen, mul_add, mul_one, add_mul, neg_one_smul,
          add_comm _ (_ * _ * _), add_assoc, add_neg_cancel, add_zero, mul_assoc,
          ← W_cons] at h
      exact h

theorem betti_ext (x y : C) {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TWords R α n →ₗ[R] M}
    (h : ∀ p : πpath x y, f (b.betti R n p) = g (b.betti R n p)) : f = g := by
  refine LinearMap.ext fun u => ?_
  induction u using b.betti_induction x y with
  | add _ _ i j => rw [map_add, map_add, i, j]
  | smul _ _ i => rw [map_smul, map_smul, i]
  | path p => exact h p

/-! ## Universal property for representations in series -/

section
variable (s : PathSeries C R β n)

/-- Loop extension, by substitution. The image of `X i` is the
image of the i-th loop minus one. -/
def liftLoop (x : C) : TWords R α n →ₐ[R] TWords R β n :=
  Series.subst (fun i => s.app (b.gen x i) - 1) (by simp)

@[simp] theorem liftLoop_X (x : C) (i : α) :
    b.liftLoop s x (X i) = s.app (b.gen x i) - 1 := subst_X ..

@[simp] theorem liftLoop_betti (p : πpath x x) :
    b.liftLoop s x (b.betti R n p) = s.app p := by
  have h : (b.liftLoop s x).toMonoidHom.comp ((b.bettiSeries R n).loopHom x) =
      s.loopHom x := by
    apply b.hom_ext
    intro i
    change b.liftLoop s x (b.betti R n _) = s.app _
    simp
  exact DFunLike.congr_fun h p

/-- Linear extension of a multiplicative path series with
augmentation one, via Betti paths. -/
def lift (x y : C) : TWords R α n →ₗ[R] TWords R β n :=
  (LinearMap.mulLeft R (s.app (b.refPath x y))).comp (b.liftLoop s x).toLinearMap

theorem lift_apply (x y : C) (f : TWords R α n) :
    b.lift s x y f = s.app (b.refPath x y) * b.liftLoop s x f := rfl

@[simp] theorem lift_one (x y : C) :
    b.lift s x y 1 = s.app (b.refPath x y) := by simp [lift_apply]

@[simp] theorem lift_betti (p : πpath x y) :
    b.lift s x y (b.betti R n p) = s.app p := by
  have h : b.betti R n p = b.betti R n (p.trans (b.refPath y x)) := by simp
  rw [h, lift_apply, liftLoop_betti, ← s.app_trans]
  simp

@[simp] theorem aug_liftLoop (x : C) (f : TWords R α n) :
    aug (b.liftLoop s x f) = aug f := aug_subst ..

@[simp] theorem aug_lift (x y : C) (f : TWords R α n) :
    aug (b.lift s x y f) = aug f := by simp [lift_apply]

theorem orderGE_lift (x y : C) {f : TWords R α n} {m : ℕ}
    (hf : f.OrderGE m) : (b.lift s x y f).OrderGE m := by
  rw [lift_apply, liftLoop]
  exact (hf.subst _ _).mul_left _

/-- Compatibility with mapping coefficients (fixed endpoints). -/
theorem map_lift [CommRing S] (s' : PathSeries C S β n) (φ : R →+* S)
    (x y : C) (h : ∀ p : πpath x y, Series.map φ (s.app p) = s'.app p)
    (f : TWords R α n) :
    Series.map φ (b.lift s x y f) = b.lift s' x y (Series.map φ f) := by
  induction f using b.betti_induction x y with
  | add _ _ i j => simp only [map_add, i, j]
  | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
  | path _ => rw [lift_betti, h, map_betti, lift_betti]

end

/-! ## Functoriality -/

/-! ## Change of coordinates -/

variable [Finite β]

/-- Change of coordinates representing path classes from `x` to `y`. -/
def changeBasis (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C β)
    (x y : C) : TWords R α n ≃ₗ[R] TWords R β n :=
  LinearEquiv.ofLinearMap (b.lift (b'.bettiSeries R n) x y) (b'.lift (b.bettiSeries R n) x y)
    (b'.betti_ext x y (by simp)) (b.betti_ext x y (by simp))

section
variable (b' : PathBasis C β)
variable {γ : Type*} [Finite γ]

@[simp] theorem changeBasis_symm (x y : C) :
    (b.changeBasis R n b' x y).symm = b'.changeBasis R n b x y := rfl

theorem changeBasis_apply (x y : C) (v : TWords R α n) :
    b.changeBasis R n b' x y v = b.lift (b'.bettiSeries R n) x y v := rfl

@[simp] theorem changeBasis_betti (p : πpath x y) :
    b.changeBasis R n b' x y (b.betti R n p) = b'.betti R n p :=
  b.lift_betti (b'.bettiSeries R n) p

@[simp] theorem changeBasis_self (x y : C) :
    b.changeBasis R n b x y = .refl R _ :=
  LinearEquiv.toLinearMap_injective (b.betti_ext x y (by simp))

@[simp] theorem changeBasis_changeBasis (b'' : PathBasis C γ) (x y : C)
    (v : TWords R α n) :
    b'.changeBasis R n b'' x y (b.changeBasis R n b' x y v) =
      b.changeBasis R n b'' x y v := by
  induction v using b.betti_induction x y <;> simp [*]

@[simp] theorem changeBasis_one (x y : C) :
    b.changeBasis R n b' x y 1 = b'.betti R n (b.refPath x y) :=
  b.lift_one (b'.bettiSeries R n) x y

@[simp] theorem aug_changeBasis (x y : C) (v : TWords R α n) :
    aug (b.changeBasis R n b' x y v) = aug v := b.aug_lift ..

@[simp] theorem orderGE_changeBasis (x y : C) (v : TWords R α n) (m : ℕ) :
    (b.changeBasis R n b' x y v).OrderGE m ↔ v.OrderGE m := by
  refine ⟨fun h => ?_, b.orderGE_lift _ x y⟩
  rw [← (b.changeBasis R n b' x y).symm_apply_apply v, changeBasis_symm]
  exact b'.orderGE_lift _ x y h

theorem map_changeBasis [CommRing S] (φ : R →+* S) (x y : C) (v : TWords R α n) :
    Series.map φ (b.changeBasis R n b' x y v) =
      b.changeBasis S n b' x y (Series.map φ v) := by
  simp only [changeBasis_apply]
  apply map_lift
  simp

end

/-! ## Transport -/

/-- Moving the endpoint along `p`, with simultaneous change of coordinates. -/
def transport (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C β)
    (a : C) (p : πpath x y) : TWords R α n ≃ₗ[R] TWords R β n :=
  (b.changeBasis R n b' a x).trans (Units.mulLeftLinearEquiv R _ (b'.isUnit_betti p).unit)

variable (b' : PathBasis C β)

theorem transport_apply (a : C) (p : πpath x y) (v : TWords R α n) :
    b.transport R n b' a p v =
      b'.betti R n p * b.changeBasis R n b' a x v := rfl

@[simp] theorem transport_betti (p : πpath x y) (q : πpath a x) :
    b.transport R n b' a p (b.betti R n q) = b'.betti R n (q.trans p) := by
  rw [transport_apply, changeBasis_betti, betti_trans]

@[simp] theorem transport_refl (a x : C) :
    b.transport R n b' a (refl x) = b.changeBasis R n b' a x :=
  LinearEquiv.ext fun _ => by simp [transport_apply]

theorem transport_same (a : C) (p : πpath x y) (v : TWords R α n) :
    b.transport R n b a p v = b.betti R n p * v := by simp [transport_apply]

theorem transport_transport {γ : Type*} [Finite γ] (b'' : PathBasis C γ)
    (a : C) (p : πpath x y) (q : πpath y z) (v : TWords R α n) :
    b'.transport R n b'' a q (b.transport R n b' a p v) =
      b.transport R n b'' a (p.trans q) v := by
  induction v using b.betti_induction a x <;> simp [*, -betti_trans]

@[simp] theorem transport_symm (a : C) (p : πpath x y) :
    (b.transport R n b' a p).symm = b'.transport R n b a p.symm :=
  LinearEquiv.ext fun _ => (b.transport R n b' a p).injective (by simp [transport_transport])

@[simp] theorem aug_transport (a : C) (p : πpath x y) (v : TWords R α n) :
    aug (b.transport R n b' a p v) = aug v := by simp [transport_apply]

@[simp] theorem orderGE_transport (a : C) (p : πpath x y) (v : TWords R α n) (m : ℕ) :
    (b.transport R n b' a p v).OrderGE m ↔ v.OrderGE m := by
  constructor
  · intro h
    rw [← (b.transport R n b' a p).symm_apply_apply v, transport_symm, transport_apply]
    exact OrderGE.mul_left (by simpa) _
  · intro h
    rw [transport_apply]
    exact OrderGE.mul_left (by simpa) _

theorem map_transport [CommRing S] (φ : R →+* S) (a : C) (p : πpath x y) (v : TWords R α n) :
    Series.map φ (b.transport R n b' a p v) =
      b.transport S n b' a p (Series.map φ v) := by
  simp [transport_apply, map_changeBasis]

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_BasisSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path basis existence specification for smooth affine curves

Also coordinates on additive characters.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

section
variable {C : Type*} [TopologicalSpace C]

/-- An additive character as a multiplicative homomorphism. -/
def LoopChar.hom {x : C} (f : LoopChar x) :
    FundamentalGroup C x →* Multiplicative ℂ where
  toFun p := Multiplicative.ofAdd (f p)
  map_one' := congrArg Multiplicative.ofAdd f.refl
  map_mul' p q := congrArg Multiplicative.ofAdd ((f.trans q p).trans (add_comm ..))

namespace PathBasis
variable {α : Type*} (b : PathBasis C α)

theorem char_ext {x : C} {f g : LoopChar x}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  have he : f.hom = g.hom := b.hom_ext (fun i => congrArg Multiplicative.ofAdd (h i))
  exact LoopChar.ext fun p => congrArg Multiplicative.toAdd (DFunLike.congr_fun he p)

/-- Additive characters are determined freely on the basis loops. -/
def equivLoopChar (x : C) : LoopChar x ≃ₗ[ℂ] (α → ℂ) where
  toFun f i := f (b.gen x i)
  invFun u :=
    LoopChar.mk
      (fun p => (FreeGroup.lift (fun i => Multiplicative.ofAdd (u i))
        (b.equiv p)).toAdd)
      (by simp [add_comm])
  left_inv f := b.char_ext (by simp)
  right_inv u := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equivLoopChar_apply (x : C) (f : LoopChar x) (i : α) :
    b.equivLoopChar x f i = f (b.gen x i) := rfl

@[simp] theorem equivLoopChar_symm_gen (x : C) (u : α → ℂ) (i : α) :
    (b.equivLoopChar x).symm u (b.gen x i) = u i :=
  congrFun ((b.equivLoopChar x).apply_symm_apply u) i

end PathBasis
end

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Matrices
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices in word bases, and triangularity

Matrices act on columns. The associated graded map of a lift of
a path series consists of tensor powers of the map on single
letters. In particular, lift is bijective when the map on single
letters is.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Function Matrix

variable {R S α β γ : Type*} {b : Bound} {m n k : ℕ}

namespace Series
variable [CommRing R]

section
variable [Finite α] [Finite β] [Finite γ] [DecidableEq α]

/-- Matrix in word coordinates. -/
abbrev toMatrix :
    (TWords R α n →ₗ[R] TWords R β m) ≃ₗ[R] Matrix (Word β m) (Word α n) R :=
  LinearMap.toMatrix (basis R α n) (basis R β m)

variable (f : TWords R α n →ₗ[R] TWords R β m)

theorem toMatrix_apply (v : Word β m) (w : Word α n) :
    toMatrix f v w = f (W w) v := by
  simp [toMatrix, LinearMap.toMatrix_apply]

theorem toMatrix_mulVec (x : TWords R α n) :
    toMatrix f *ᵥ x.coeff = (f x).coeff := by
  simpa using LinearMap.toMatrix_mulVec_equivFun (basis R α n) (basis R β m) f x

theorem toMatrix_comp [DecidableEq β] (g : TWords R β m →ₗ[R] TWords R γ k) :
    toMatrix (g.comp f) = toMatrix g * toMatrix f :=
  LinearMap.toMatrix_comp ..

theorem isUnit_toMatrix (g : TWords R α n →ₗ[R] TWords R α n) :
    IsUnit (toMatrix g) ↔ Bijective g :=
  (LinearMap.isUnit_toMatrix_iff _).trans (Module.End.isUnit_iff _)

theorem toMatrix_map_iff [CommRing S] (g : TWords S α n →ₗ[S] TWords S β m)
    (φ : R →+* S) :
    (toMatrix f).map φ = toMatrix g ↔
      ∀ x, map φ (f x) = g (map φ x) := by
  constructor
  · intro h x
    induction x using Series.induction with
    | zero => simp
    | add _ _ i j => simp [i, j]
    | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
    | word l hl =>
      ext q hq
      rw [map_W, map_apply]
      simpa [toMatrix_apply] using Matrix.ext_iff.mpr h ⟨q, hq⟩ ⟨l, hl⟩
  · intro h
    ext v w
    rw [Matrix.map_apply, toMatrix_apply, toMatrix_apply, ← map_apply, h, map_W]

/-- Square case: invertible matrix of a linear equivalence in word coordinates. -/
abbrev toGL (e : TWords R α n ≃ₗ[R] TWords R α n) : GL (Word α n) R :=
  LinearEquiv.toGL (basis R α n) (basis R α n) e

variable (e d : TWords R α n ≃ₗ[R] TWords R α n)

theorem toGL_symm : toGL e.symm = (toGL e)⁻¹ := LinearEquiv.toGL_symm ..

theorem toGL_map_iff [CommRing S] (e' : TWords S α n ≃ₗ[S] TWords S α n)
    (φ : R →+* S) :
    GeneralLinearGroup.map φ (toGL e) = toGL e' ↔
      ∀ x, map φ (e x) = e' (map φ x) :=
  Units.ext_iff.trans (toMatrix_map_iff e.toLinearMap e'.toLinearMap φ)

theorem toMatrix_triangular_iff :
    (∀ v w, v.val.length < w.val.length → toMatrix f v w = 0) ↔
      (∀ x i, x.OrderGE i → (f x).OrderGE i) := by
  constructor
  · intro h x i hx v hv
    rw [← sum_W x, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_smul, smul_apply]
    by_cases hw : w.val.length < i
    · rw [hx _ hw, zero_smul]
    by_cases hm : v.length ≤ m
    · rw [← toMatrix_apply f ⟨v, hm⟩ w, h _ _ (hv.trans_le (not_lt.mp hw)), smul_zero]
    · rw [apply_of_length_gt _ (not_le.mp hm), smul_zero]
  · intro h v w hvw
    rw [toMatrix_apply]
    exact h _ _ (orderGE_W _) _ hvw

end

/-! ## Leading terms -/

theorem OrderGE.mul_append {f g : Series R α b} {l q : List α}
    (hf : f.OrderGE l.length) (hg : g.OrderGE q.length)
    (h : b.Allows (l ++ q).length) :
    (f * g) (l ++ q) = f l * g q := by
  rw [mul_apply _ _ h, sum_splits]
  rw [Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp
  · intro i hi hne
    simp only [Finset.mem_range, List.length_append] at hi
    rcases lt_or_gt_of_ne hne with hi' | hi'
    · rw [hf _ (by rw [List.length_take]; omega), zero_mul]
    · rw [hg _ (by rw [List.length_drop, List.length_append]; omega), mul_zero]

theorem OrderGE.leading_mul_left {f : Series R α b} {l : List α}
    (hf : f.OrderGE l.length) (g : Series R α b) :
    (g * f) l = aug g * f l := by
  by_cases h : b.Allows l.length
  · exact OrderGE.mul_append (l := []) (orderGE_zero _) hf h
  · rw [apply_long _ h, apply_long _ h, mul_zero]

theorem mul_single_letter (f g : Series R α b) (i : α) :
    (f * g) [i] = aug f * g [i] + f [i] * aug g := by
  by_cases h : b.Allows [i].length
  · simp [mul_apply _ _ h, sum_splits_cons, aug_apply]
  · simp [apply_long _ h]

theorem prod_leading {x : α → Series R β b} (hx : ∀ i, aug (x i) = 0)
    {l : List α} {q : List β} (he : q.length = l.length)
    (hq : b.Allows q.length) :
    (l.map x).prod q = (List.zipWith (fun j i => x i [j]) q l).prod := by
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    simp only [List.map_cons, List.prod_cons, List.zipWith_cons_cons]
    rw [← ih he (hq.mono (by simp))]
    exact OrderGE.mul_append (l := [j]) (orderGE_one.mpr (hx _))
      (he.symm ▸ orderGE_prod hx l) hq

theorem prod_triangle [DecidableEq α]
    {x : α → Series R α b} (hx : ∀ i, aug (x i) = 0)
    {r : R} (hd : b.Allows 1 → ∀ j i, x i [j] = if j = i then r else 0)
    {l q : List α} (he : q.length ≤ l.length) (hq : b.Allows q.length) :
    (l.map x).prod q = if q = l then r ^ l.length else 0 := by
  rcases he.lt_or_eq with he | he
  · rw [orderGE_prod hx l q he, ite_eq_right (by rintro rfl; exact lt_irrefl _ he)]
  rw [prod_leading hx he hq]
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    rw [List.zipWith_cons_cons, List.prod_cons, hd (hq.mono (by simp))]
    rw [ih he.le (hq.mono (by simp)) he]
    by_cases h : j = i <;> simp [h, pow_succ']

theorem subst_single [Fintype α]
    (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (j : β) :
    subst x hx f [j] = ∑ i, x i [j] * f [i] := by
  have ht (i : α) : aug (tail i f) = f [i] := tail_apply i f []
  conv_lhs => rw [← split_tail f]
  simp [mul_single_letter, hx, ht]

/-! ## Invertibility by linear terms -/

theorem bijective_subst_id_linear [DecidableEq α] [Finite α]
    (x : α → TWords R α n) (hx : ∀ i, aug (x i) = 0)
    (hd : 1 ≤ n → ∀ j i, x i [j] = if j = i then 1 else 0) :
    Bijective (subst x hx) := by
  apply (isUnit_toMatrix (subst x hx).toLinearMap).mp
  apply BlockUnitriangular.isUnit (b := fun w => OrderDual.toDual w.val.length)
  intro v w hvw
  rw [toMatrix_apply, AlgHom.toLinearMap_apply, subst_W, Matrix.one_apply]
  rw [prod_triangle hx hd (le_of_not_gt hvw) v.isLe]
  simp [BWord.ext_iff]

section
variable [Fintype α] [Finite β] [DecidableEq β]

theorem bijective_subst_comp
    (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (y : β → TWords R α n) (hy : ∀ i, aug (y i) = 0)
    (h : 1 ≤ n →
      Matrix.of (fun j i => x i [j]) * Matrix.of (fun j i => y i [j]) = 1) :
    Bijective (subst x hx ∘ subst y hy) := by
  simp only [Function.comp_def, subst_subst]
  apply bijective_subst_id_linear
  intro hn j i
  rw [subst_single, ← Matrix.one_apply, ← h hn]
  rfl

end

/-- Invertible linear terms suffice to make a substitution invertible. -/
theorem bijective_subst [Fintype α] [Finite β]
    (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (h : 1 ≤ n → Bijective (Matrix.of (fun j i => x i [j])).mulVec) :
    Bijective (subst x hx) := by
  classical
  let := Fintype.ofFinite β
  let M := Matrix.of (fun j i => x i [j])
  obtain ⟨N, hN⟩ : ∃ N : Matrix α β R, 1 ≤ n → M * N = 1 ∧ N * M = 1 := by
    by_cases hn : 1 ≤ n
    · have hM : Bijective M.mulVec := h hn
      obtain ⟨N,hN⟩ := mulVec_surjective_iff_exists_right_inverse.mp hM.2
      refine ⟨N, fun _ => ⟨hN, Matrix.ext_of_mulVec_single fun i => hM.1 ?_⟩⟩
      rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hN, Matrix.one_mul, Matrix.mul_one]
    · exact ⟨0, fun h => (hn h).elim⟩
  let y (j : β) : TWords R α n := ∑ i, N i j • X i
  have hy : ∀ j, aug (y j) = 0 := by simp [y]
  have hy' (hn : 1 ≤ n) : Matrix.of (fun i j => y j [i]) = N := by
    ext; simp [y, hn]
  constructor
  · exact (bijective_subst_comp y hy x hx (fun hn => by rw [hy' hn]; exact (hN hn).2)).1.of_comp
  · exact (bijective_subst_comp x hx y hy (fun hn => by rw [hy' hn]; exact (hN hn).1)).2.of_comp



/-! ## Left regular representation -/

section
variable [Finite α] [DecidableEq α]

/-- Left multiplication matrix as an algebra homomorphism. -/
abbrev leftMatrix : TWords R α n →ₐ[R] Matrix (Word α n) (Word α n) R :=
  Algebra.leftMulMatrix (basis R α n)

variable (f : TWords R α n)

theorem leftMatrix_eq : leftMatrix f = toMatrix (LinearMap.mulLeft R f) := rfl

theorem leftMatrix_apply (v w : Word α n) :
    leftMatrix f v w = (f * W w : TWords R α n) v :=
  toMatrix_apply (LinearMap.mulLeft R f) _ _

theorem leftMatrix_mulVec (g : TWords R α n) :
    leftMatrix f *ᵥ g.coeff = (f * g).coeff :=
  toMatrix_mulVec (LinearMap.mulLeft R f) _

theorem map_leftMatrix [CommRing S] (φ : R →+* S) :
    (leftMatrix f).map φ = leftMatrix (map φ f) := by
  ext; simp [leftMatrix_apply, ← map_apply]

theorem blockUnitriangular_leftMatrix (hf : aug f = 1) :
    (leftMatrix f).BlockUnitriangular (fun w => OrderDual.toDual w.val.length) := by
  intro v w h
  rw [leftMatrix_apply,
      ((orderGE_W (R := R) w.val).mono (le_of_not_gt h)).leading_mul_left]
  simp [hf, Matrix.one_apply, BWord.ext_iff, eq_comm]

end

end Series

open Series

variable {C : Type*} [TopologicalSpace C] [CommRing R]

namespace PathBasis

section
variable (b : PathBasis C α) (s : PathSeries C R β n)

/-- Matrix on the first graded piece (zero if truncated before length one). -/
def firstMatrix (x : C) : Matrix β α R :=
  Matrix.of (fun j i => s.app (b.gen x i) [j])

theorem single_gen_sub (x : C) (j : β) (i : α) :
    (s.app (b.gen x i) - 1) [j] = b.firstMatrix s x j i := by
  simp [firstMatrix]

theorem bijective_liftLoop [Fintype α] [Finite β] (x : C)
    (h : 1 ≤ n → Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.liftLoop s x) := by
  apply bijective_subst
  simp only [single_gen_sub]
  exact h

theorem bijective_lift [Fintype α] [Finite β] (x y : C)
    (h : 1 ≤ n → Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.lift s x y) :=
  (IsUnit.isUnit_iff_mulLeft_bijective.mp (s.isUnit_app (b.refPath x y))).comp
    (b.bijective_liftLoop s x h)

variable [Finite α] [Finite β] [DecidableEq α]

theorem toMatrix_lift_triangular (x y : C) (v : Word β n) (w : Word α n)
    (h : v.val.length < w.val.length) :
    toMatrix (b.lift s x y) v w = 0 :=
  (toMatrix_triangular_iff _).mpr (fun _ _ => b.orderGE_lift s x y) v w h

end

section
variable (b : PathBasis C α) [Finite α] [DecidableEq α]

/-- Transport matrix. -/
def transportGL (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C α)
    (a : C) {x y : C} (p : πpath x y) : GL (Word α n) R :=
  toGL (b.transport R n b' a p)

variable (b' : PathBasis C α) (a : C) {x y z : C}

theorem transportGL_val (p : πpath x y) :
    (b.transportGL R n b' a p).val = toMatrix (b.transport R n b' a p).toLinearMap := rfl

theorem transportGL_symm (p : πpath x y) :
    b.transportGL R n b' a p.symm = (b'.transportGL R n b a p)⁻¹ := by
  rw [transportGL, transportGL, ← toGL_symm, transport_symm]

@[simp] theorem map_transportGL [CommRing S] (φ : R →+* S) (p : πpath x y) :
    GeneralLinearGroup.map φ (b.transportGL R n b' a p) =
      b.transportGL S n b' a p :=
  (toGL_map_iff ..).mpr (b.map_transport b' φ a p)

theorem transportGL_same (p : πpath x y) :
    (b.transportGL R n b a p).val = leftMatrix (b.betti R n p) := by
  rw [transportGL_val, leftMatrix_eq]
  exact congrArg _ (LinearMap.ext fun v => b.transport_same a p v)

theorem toMatrix_lift_mul_transportGL [Finite β] [DecidableEq β]
    (s : PathSeries C R β n) (p : πpath x y) :
    toMatrix (b'.lift s a y) * (b.transportGL R n b' a p).val =
      leftMatrix (s.app p) * toMatrix (b.lift s a x) := by
  rw [transportGL_val, leftMatrix_eq, ← toMatrix_comp, ← toMatrix_comp]
  apply congrArg
  exact b.betti_ext a x (by simp [-betti_trans])

end

/-! ## A basis of actual paths

When assigning word coordinates, `W l` represents an integral linear combination
of paths (expand each letter as class of generator minus 1). It can also be
useful to have a basis of *single* paths.
-/

section
variable (b : PathBasis C α)

/-- Path corresponding to a positive word. -/
def wordPath (x y : C) (l : List α) : πpath x y :=
  b.equiv.symm ((l.map FreeGroup.of).prod)

@[simp] theorem equiv_wordPath (x y : C) (l : List α) :
    b.equiv (b.wordPath x y l) = (l.map FreeGroup.of).prod :=
  b.equiv.apply_symm_apply _

@[simp] theorem wordPath_nil (x y : C) :
    b.wordPath x y [] = b.refPath x y := rfl

end

end PathBasis

namespace PathBasis

variable (b : PathBasis C α) [Finite α]

theorem span_betti_coeff (x y : C) :
    Submodule.span R (Set.range fun p : πpath x y => (b.betti R n p).coeff) = ⊤ := by
  refine top_unique fun v hv => ?_
  clear hv
  obtain ⟨v, rfl⟩ := (coeffEquivₗ R).surjective v
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul r _ i => rw [map_smul]; exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p,rfl⟩

theorem matrix_ext (x y : C) {A B : Matrix β (Word α n) R}
    (h : ∀ p : πpath x y, A *ᵥ (b.betti R n p).coeff = B *ᵥ (b.betti R n p).coeff) :
    A = B := by
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨v,hv⟩ := (coeffEquivₗ R).surjective (Pi.single i (1 : R))
  rw [← hv]
  clear hv
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add, mulVec_add, mulVec_add, i, j]
  | smul _ _ i => rw [map_smul, mulVec_smul, mulVec_smul, i]
  | path p => exact h p

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_PeriodDefs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Curve periods

Data-level definition of the field generated by iterated integrals of regular
1-forms on smooth affine curves, over the algebraic numbers.

Paths piecewise smooth on `[0,1]`, with algebraic endpoints. We allow piecewise
C¹; the field is the same with C∞ paths via homotopy invariance. The smoothness
condition is on all regular functions on the curve (in particular, on coordinates
for a closed immersion in affine space). Integrals specified as actual nested
ordinary integrals using finite expressions ∑ f dg. We write words in
*reverse chronological* order. Values of derivatives at breakpoints don't matter.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {ι : k →+* ℂ}

/-- Piecewise C¹ on `[0, 1]`. -/
def PiecewiseSmooth (c : ℝ → Sol ι A) : Prop :=
  ContinuousOn c (Set.Icc 0 1) ∧
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i, i < n → t i < t (i+1) ∧
        ∀ f : A, ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i+1)))

/-- Pullback of a differential along a path. -/
def pullCoeff (c : ℝ → Sol ι A) (e : List (A × A)) (t : ℝ) : ℂ :=
  (e.map fun p => c t p.1 * deriv (fun s => c s p.2) t).sum

/-- Generating curve periods. -/
def periods : Set ℂ :=
  {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra qbar A) (_ : SmoothCurve qbar A)
    (c : ℝ → Sol (algebraMap qbar ℂ) A),
    PiecewiseSmooth c ∧ (∀ f, c 0 f ∈ qbar) ∧ (∀ f, c 1 f ∈ qbar) ∧
      ∃ l, z = wordIntegral (pullCoeff c) l 1}

/-- The curve period field of the subspace theorem. -/
def periodField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar periods

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_Comparison
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated path comparison

The comparison is by actual iterated integrals of regular forms, reverse timeline
convention, from Magnus coordinates (Word) given by a free path basis. Intrinsic
identification of source with truncated path module: see `Paths.Quotient`.

Whenever the forms give a de Rham basis, this comparison is bijective. In fact it
is triangular with leading blocks the tensor powers of first comparison.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Analytic Matrix Module Series

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}

/-- Forms giving a de Rham basis. -/
structure IsFormBasis (ω : α → Ω[A⁄k]) : Prop where
  independent : LinearIndependent k (fun i => classOf k A (ω i))
  span : Submodule.span k (Set.range (fun i => classOf k A (ω i))) = ⊤

namespace IsFormBasis

variable {ω : α → Ω[A⁄k]}

def basis (h : IsFormBasis ω) : Basis α k (HdR k A) :=
  Basis.mk h.independent (ge_of_eq h.span)

@[simp] theorem basis_apply (h : IsFormBasis ω) (i) : h.basis i = classOf k A (ω i) := by
  simp [basis]

end IsFormBasis

namespace PathBasis

theorem pathConnected {C : Type*} [TopologicalSpace C] [Nonempty C] (b : PathBasis C α) :
    PathConnectedSpace C :=
  ⟨inferInstance, b.joined⟩

theorem connectedOfPt {C : Type*} [TopologicalSpace C] (b : PathBasis C α)
    (x : C) : ConnectedSpace C := by
  have : Nonempty C := ⟨x⟩
  have := b.pathConnected
  infer_instance

end PathBasis
end

section

variable {C α β : Type*} [TopologicalSpace C] [Plots C] {x y : C}

/-- The holonomy path series (needs analytic curve). -/
def holonomySeries [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C) :
    PathSeries C ℂ α n where
  app := holonomy (.fin n) ω
  aug_app := aug_holonomy _ _
  app_trans := holonomy_trans _ _

@[simp] theorem holonomySeries_app [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C)
    (γ : πpath x y) :
    (holonomySeries n ω).app γ = holonomy (.fin n) ω γ := rfl

namespace PathBasis

variable [IsAnalyticCurve C] [Finite β] (b : PathBasis C β) (n : ℕ)

/-- Comparison from Betti to de Rham in coordinates.
An abbreviation of `lift`; use its API. -/
abbrev comparison (ω : α → OneForm C) (x y : C) :
    TWords ℂ β n →ₗ[ℂ] TWords ℂ α n :=
  b.lift (holonomySeries n ω) x y

variable (ω : α → OneForm C)

@[simp] theorem comparison_betti (γ : πpath x y) :
    b.comparison n ω x y (b.betti ℂ n γ) = holonomy (.fin n) ω γ :=
  b.lift_betti _ _

end PathBasis
end

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {α β : Type*} {x y : Sol ι A}

/-- Regular holonomy. -/
abbrev regularHolonomy (ω : α → Ω[A⁄k]) (b : Bound) (γ : πpath x y) :
    Series ℂ α b :=
  holonomy b (oneForm ι ∘ ω) γ

theorem regularHolonomy_apply {b : Bound} (ω : α → Ω[A⁄k]) (γ : πpath x y)
    {l} (hl : b.Allows l.length) :
    regularHolonomy ω b γ l = regularWord γ (l.map ω) := by
  rw [regularWord, List.map_map, regularHolonomy, holonomy_apply _ _ hl]

namespace PathBasis

/-- The first period matrix. -/
def firstPeriod (b : PathBasis (Sol ι A) β) (ω : α → Ω[A⁄k])
    (x : Sol ι A) : Matrix α β ℂ :=
  Matrix.of (fun i j => regularWord (b.gen x j) [ω i])

section

variable (b : PathBasis (Sol ι A) β) [IsAnalyticCurve (Sol ι A)]

theorem firstMatrix_eq (ω : α → Ω[A⁄k]) (n : ℕ) (hn : 1 ≤ n) (x : Sol ι A) :
    b.firstMatrix (holonomySeries n (oneForm ι ∘ ω)) x = b.firstPeriod ω x := by
  ext
  exact regularHolonomy_apply _ _ (l := [_]) hn

end

section

variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) β) {ω : α → Ω[A⁄k]}

theorem bijective_firstPeriod [Fintype β] [Finite α]
    (h : IsFormBasis ω) (x : Sol ι A) :
    Function.Bijective (b.firstPeriod ω x).mulVec := by
  classical
  let := ι.toAlgebra
  let := Fintype.ofFinite α
  have := b.connectedOfPt x
  obtain ⟨e, he⟩ := Perfect.equiv_exists x
  let a := (h.basis.baseChange ℂ).map (e.trans (b.equivLoopChar x))
  let d := Pi.basisFun ℂ β
  have : b.firstPeriod ω x = (d.toMatrix a)ᵀ := by
    ext i j
    rw [transpose_apply, Basis.toMatrix_apply]
    simp only [d, Pi.basisFun_repr, a, Basis.map_apply, Basis.baseChange_apply,
      IsFormBasis.basis_apply, LinearEquiv.trans_apply, equivLoopChar_apply, he]
    rfl
  rw [this]
  refine Function.bijective_iff_has_inverse.mpr ⟨(a.toMatrix d)ᵀ.mulVec, ?_, ?_⟩ <;>
    intro <;> rw [mulVec_mulVec, ← transpose_mul, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self,
      transpose_one, one_mulVec]

theorem bijective_comparison [IsAnalyticCurve (Sol ι A)] [Finite β] [Finite α]
    (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    Function.Bijective (b.comparison n (oneForm ι ∘ ω) x y) := by
  let := Fintype.ofFinite β
  refine b.bijective_lift _ _ _ (fun hn => ?_)
  rw [firstMatrix_eq _ _ _ hn]
  exact b.bijective_firstPeriod h x

end

variable [Finite α] [DecidableEq α]

open Classical in
/-- Path comparison in word coordinates: the GL taking every Betti path to its
regular holonomy. Use for de Rham bases on smooth curves; guarded to return 1
if no such GL exists. -/
def compGL (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) : GL (Word α n) ℂ :=
  if h : ∃ P : GL (Word α n) ℂ, ∀ γ : πpath x y,
      P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff then
    h.choose
  else 1

theorem compGL_of_spec (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) (P : GL (Word α n) ℂ)
    (h : ∀ γ : πpath x y, P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff) :
    b.compGL ω n x y = P := by
  unfold compGL
  split
  next he => exact Units.ext (b.matrix_ext x y (fun γ => (he.choose_spec γ).trans (h γ).symm))
  next he => exact (he ⟨P, h⟩).elim

variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]}

theorem compGL_val [IsAnalyticCurve (Sol ι A)] (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    (b.compGL ω n x y).val = Series.toMatrix (b.comparison n (oneForm ι ∘ ω) x y) := by
  obtain ⟨P, hP⟩ := (Series.isUnit_toMatrix _).mpr (b.bijective_comparison h n x y)
  rw [b.compGL_of_spec _ _ _ _ P, hP]
  intro γ
  rw [hP, Series.toMatrix_mulVec, comparison_betti]

attribute [local instance] analyticCurve

variable [CurveTopo]

theorem compGL_betti (h : IsFormBasis ω) (n : ℕ) (γ : πpath x y) :
    (b.compGL ω n x y).val *ᵥ (b.betti ℂ n γ).coeff =
      (regularHolonomy ω (.fin n) γ).coeff := by
  rw [b.compGL_val h, Series.toMatrix_mulVec, comparison_betti]

theorem compGL_transport (b' : PathBasis (Sol ι A) α) (h : IsFormBasis ω)
    (n : ℕ) (a : Sol ι A) (γ : πpath x y) :
    (b'.compGL ω n a y).val * (b.transportGL ℂ n b' a γ).val =
      leftMatrix (regularHolonomy ω (.fin n) γ) * (b.compGL ω n a x).val := by
  rw [b'.compGL_val h, b.compGL_val h]
  exact b.toMatrix_lift_mul_transportGL ..

theorem compGL_triangular (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (hlt : v.val.length < w.val.length) :
    b.compGL ω n x y v w = 0 := by
  rw [b.compGL_val h]
  exact b.toMatrix_lift_triangular _ _ _ _ _ hlt

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Splitting
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splittings of finite étale algebras

Given points over a fixed map R→S, evaluation at these points is a
candidate splitting. We collect criteria and formulas, particularly
with S a field. We also give a trace criterion for étaleness.

For covers, use `A.IsSplitting x` (over an arbitrary target ring) where
`x` enumerates fiber points. In particular over an algebraically closed field
use `A.isSplitting` for the identity enumeration; or over any field use
`IsSplitting.of_injective` / `isSplitting_of_card`. Methods include
`trace`, `charpoly`, `basis`, `matrix_mul` and `idempotent_zero`.
`A.traceDual b` is the dual basis for the trace pairing; `A.dual b` then
gives access to the generic API in `EtaleTrace.Dual`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Module Polynomial

variable {R A S B K : Type} [CommRing R] [CommRing A] [CommRing S]
  [CommRing B] [Field K] [Algebra R A] [Algebra S B]
  {σ : R →+* S} {τ : R →+* K}

namespace Sol

variable {I J : Type}

namespace IsSplitting

variable {x : I → Sol σ A} (h : IsSplitting x)

include h in
theorem injective [Nontrivial S] : Function.Injective x := by
  classical
  intro i j hij
  have H (b : I → S) : b i = b j := by
    induction b using h.isChange.induction with
    | smul => simp [hij]
    | add _ _ h₁ h₂ => simp [h₁,h₂]
  by_contra hne
  simpa [hne] using H (Pi.single j 1)

variable [Fintype I]

variable [Module.Free R A] [Module.Finite R A]
include h

theorem card [Nontrivial S] : Fintype.card I = finrank R A := by
  have : Nontrivial R := σ.domain_nontrivial
  simpa using finrank_eq_card_basis (h.basis (Module.finBasis R A))

end IsSplitting

theorem linearIndependent (b : Basis J R A) :
    LinearIndependent K (fun x : Sol τ A => (fun j => x (b j))) := by
  let := τ.toAlgebra
  change LinearIndependent K (fun x : Sol (algebraMap R K) A => (fun j => x (b j)))
  let f : (A →ₗ[R] K) →ₗ[K] J → K := ⟨⟨fun u j => u (b j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hf : Function.Injective f := fun _ _ e => b.ext (congrFun e)
  exact ((linearIndependent_algHom_toLinearMap R A K).map' f
    (LinearMap.ker_eq_bot.mpr hf)).comp equivAlgHom equivAlgHom.injective

section Field
variable [Module.Free R A] [Module.Finite R A]

theorem finite (τ : R →+* K) : Finite (Sol τ A) :=
  (linearIndependent (Free.chooseBasis R A)).finite

theorem card_le (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) ≤ finrank R A := by
  have : Nontrivial R := τ.domain_nontrivial
  simpa using (linearIndependent (τ := τ) (Module.finBasis R A)).fintype_card_le_finrank

namespace IsSplitting

variable {x : I → Sol τ A} [Fintype I]

theorem bijective (h : IsSplitting x) : Function.Bijective x := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective)
      (h.card.symm ▸ card_le τ)⟩

theorem card_sol (h : IsSplitting x) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A :=
  (Fintype.card_congr (Equiv.ofBijective x h.bijective).symm).trans h.card

end IsSplitting

open TensorProduct

theorem card_of_finiteSplit [Algebra R K] [Algebra.IsFiniteSplit K (K ⊗[R] A)]
    [Fintype (Sol (algebraMap R K) A)] :
    Fintype.card (Sol (algebraMap R K) A) = finrank R A := by
  obtain ⟨n,⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K (K ⊗[R] A)
  have h := (IsChange.ofEquiv e).comp (IsChange.tensor R K A)
  let f := e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let x (i : Fin n) : Sol (algebraMap R K) A :=
    ⟨(Pi.evalRingHom (fun _ => K) i).comp f, fun r => congrFun (h.commutes r) i⟩
  have : IsSplitting x := h
  exact this.card_sol

variable [Algebra.Etale R A] [IsAlgClosed K]

theorem card (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A := by
  let := τ.toAlgebra
  change Fintype.card (Sol (algebraMap R K) A) = _
  exact card_of_finiteSplit

end Field
end Sol

open scoped Matrix
end OAI.NumberTheory.Transcendence

/-! ## Specialization to covers -/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Module Polynomial

variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}

variable {A}

section Field
variable (A) (τ : k →+* K) (z : K)

theorem finite_fiber : Finite (A.Fiber τ z) := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => infer_instance
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    exact @Finite.of_equiv _ _ (Sol.finite _) e.symm

instance instFintypeFiber : Fintype (A.Fiber τ z) :=
  letI := A.finite_fiber τ z
  Fintype.ofFinite _

theorem card_fiber_le : Fintype.card (A.Fiber τ z) ≤ A.deg := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => simp
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    let := Fintype.ofEquiv _ e
    rw [Fintype.card_congr e]
    exact Sol.card_le _

variable {A τ z}

variable (A) [IsAlgClosed K]

theorem card_fiber (hz : L.d.eval₂ τ z ≠ 0) : Fintype.card (A.Fiber τ z) = A.deg := by
  let e := A.fiberEquiv _ hz.isUnit
  let := Fintype.ofEquiv _ e
  rw [Fintype.card_congr e]
  exact Sol.card _

end Field

variable (A)

theorem monic_charpoly (a : A) : (A.charpoly a).Monic :=
  LinearMap.charpoly_monic _

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_RET
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.U_locPathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.U_pathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Riemann existence for finite covers: interface

We will prove `A.isCoveringMap ι` (in a separate file). `Cover.RET`
below gives our Riemann existence claims.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k}

section

variable (A : Cover L) (ι : k →+* ℂ)

def projFiber (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}) ≃ A.Fiber ι x.val :=
  Equiv.subtypeEquiv (Equiv.refl _) fun _ => Subtype.ext_iff

theorem finite_fiber_proj (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (A.projFiber ι x).symm)

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Analytic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.U_locPathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.U_pathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analytic finite covers

Using local holomorphic inverse for étale maps (`Geo.An.Etale`),
we show complex points of any finite cover give a covering space of
the punctured line, with projection holomorphic local isomorphism.
-/

section
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]

namespace Line
variable (L : Line k) (ι : k →+* ℂ)

lemma regAt_solEquiv {r : Reg} (p : Sol ι L.R) : RegAt r (L.solEquiv ι) p :=
  regAt_subtype.mpr (Sol.regAt_apply _ _)

lemma regAt_solEquiv_symm {r : Reg} (z : U (L.poles ι)) :
    RegAt r (L.solEquiv ι).symm z :=
  L.regAt_eval_coe _ _

lemma holIsoAt_solEquiv (p : Sol ι L.R) : HolIsoAt (L.solEquiv ι) p :=
  .ofHomeomorph _ (L.regAt_solEquiv ..) (L.regAt_solEquiv_symm ..)

end Line

namespace Cover
variable {L : Line k} (A : Cover L) (ι : k →+* ℂ)

lemma holIsoAt_proj (p : A.Pt ι) : HolIsoAt (A.proj ι) p :=
  (L.holIsoAt_solEquiv ι _).comp (Sol.holIsoAt_restrict L.R p)

lemma holIsoAt_z (p : A.Pt ι) : HolIsoAt A.z p :=
  (HolIsoAt.subtype_val ((isOpen_U _).mem_nhds (A.proj ι p).property)).comp (A.holIsoAt_proj ι p)

theorem isCoveringMap : IsCoveringMap (A.proj ι) :=
  (Sol.isCoveringMap_restrict L.R).homeomorph_comp (L.solEquiv ι)

def chart (x : A.Pt ι) : Chart (A.Pt ι) ℂ :=
  (A.holIsoAt_z ι x).exists_chart.choose

lemma mem_chart_source (x : A.Pt ι) : x ∈ (A.chart ι x).source :=
  (A.holIsoAt_z ι x).exists_chart.choose_spec.1

variable {ι}

lemma regAt_z_iff {X : Type*} [TopologicalSpace X] [Plots X]
    {s : X → A.Pt ι} {x : X} (hs : ContinuousAt s x) {r : Reg} :
    RegAt r (A.z ∘ s) x ↔ RegAt r s x :=
  (A.holIsoAt_z ι _).holImmersionAt.regAt_comp_iff hs

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_ProPath
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite paths

Groupoid version of the profinite completion, for homotopy classes
of paths, using Mathlib's profinite completion of the fundamental
group. `ProPath x y` is a torsor (if `x` and `y` are joined). Concrete
model via a reference path, but API and operations do not depend on
the choice thanks to density of ordinary paths.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient Function Topology
open ProfiniteGrp.ProfiniteCompletion (completion)

universe u
variable {X : Type u} [TopologicalSpace X] {w x y z : X}
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Monodromy -/

namespace ProPath

/-- Finite monodromy separates profinite loops from 1. -/
theorem eq_refl_of_forall_proAct (p : ProPath x x)
    (h : ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
      T.proAct p a = a) : p = refl x := by
  by_contra hne
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (X := ProPath x x)) (show 1 ∈ ({p} : Set _)ᶜ from Ne.symm hne)
  let A := ProPath x x ⧸ N.toSubgroup
  let q : ProPath x x →* A := QuotientGroup.mk' _
  have : Finite A := by unfold A; infer_instance
  have : DiscreteTopology A := by unfold A; infer_instance
  let T := PathAction.ofLoops ((MulAction.toPermHom A A).comp (q.comp (ofLoop x)))
  have hq (r : ProPath x x) : T.proAct r 1 = q r := by
    induction r using induction with
    | closed => exact isClosed_eq (T.lc 1).continuous QuotientGroup.continuous_mk
    | of l =>
      rw [PathAction.proAct_of, PathAction.ofLoops_loop]
      exact mul_one (q (of l))
  exact hN ((QuotientGroup.eq_one_iff _).mp ((hq p).symm.trans (h A T 1))) rfl

/-- Finite monodromy separates profinite paths. -/
theorem ext {p q : ProPath x y}
    (h : ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
      T.proAct p a = T.proAct q a) : p = q := by
  apply (trans_right_cancel_iff _ _ q.symm).mp
  rw [trans_symm]
  exact eq_refl_of_forall_proAct _ fun A _ T a => by
    rw [PathAction.proAct_trans, h A, ← PathAction.proAct_trans, trans_symm,
      PathAction.proAct_refl]
    rfl

universe v

end ProPath

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Covering
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Covering maps and monodromy

A few API additions to Mathlib's monodromy:

* Continuous lifts on a locally path connected domain are
  characterized by compatibility with monodromy.
* Coverings over such spaces embed fully faithfully into path actions.
  Also classification at a single fiber in the connected case.
* Lifting profinite paths to finite covers.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Topology

namespace πpath
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

theorem map_congr (p : πpath x y) {f g : C(X,Y)} (h : ∀ a, f a = g a) :
    p.map f = (p.map g).cast (h x) (h y) := by
  have := ContinuousMap.ext h
  subst f
  simp

end πpath

namespace PathAction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X}
  {F : X → Type*} {G : X → Type*} {H : X → Type*} (T : PathAction F) (S : PathAction G)

/-- Morphism condition. -/
def Map (g : ∀ x, F x → G x) : Prop :=
  ∀ ⦃x y⦄ (p : πpath x y) (a : F x), S.act p (g x a) = g y (T.act p a)

def renameIso (e : ∀ x, F x ≃ G x) : Iso T (T.rename e) where
  e := e
  commutes p a := by simp [rename]

def pull (f : C(Y,X)) : PathAction (fun y => F (f y)) where
  act p := T.act (p.map f)
  act_trans := by simp

end PathAction

namespace Covering

variable {E D X Y : Type*}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} (hp : IsCoveringMap p) {x y : X}

theorem monodromy_eq_iff (γ : πpath x y) (a : Pfiber p x) (b : Pfiber p y) :
    hp.monodromy γ a = b ↔
      ∃ Γ : πpath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  refine ⟨?_, fun ⟨Γ,h⟩ => hp.monodromy_eq_of_map_eq Γ h⟩
  rintro rfl
  exact ⟨_, hp.map_liftPathQuotient ..⟩

end Covering

/-! ## Profinite lifting through finite covers -/

universe u
variable {E D X Y : Type u}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {x y : X}

namespace PathAction

variable {F : X → Type u} {G : Y → Type u}
  {T : PathAction F} {S : PathAction G}

theorem Map.proAct_pull {f : C(X,Y)} {g : ∀ x, F x → G (f x)}
    (h : T.Map (S.pull f) g) [Finite (F x)] [Finite (G (f x))]
    (p : ProPath x y) (a : F x) :
    S.proAct (p.map f) (g x a) = g y (T.proAct p a) := by
  induction p using ProPath.induction
  · let : TopologicalSpace (G (f y)) := ⊥
    have : DiscreteTopology (G (f y)) := ⟨rfl⟩
    exact isClosed_eq ((S.lc _).continuous.comp (ProPath.continuous_map f))
      ((T.lc a).comp (g y)).continuous
  · rw [ProPath.map_of, proAct_of, proAct_of]
    exact h _ _

variable {H : X → Type u} {R : PathAction H} [Finite (F x)] [Finite (H x)]

theorem Map.proAct {g : ∀ x, F x → H x} (h : T.Map R g)
    (p : ProPath x y) (a : F x) :
    R.proAct p (g x a) = g y (T.proAct p a) := by
  induction p using ProPath.induction
  · let : TopologicalSpace (H y) := ⊥
    have : DiscreteTopology (H y) := ⟨rfl⟩
    exact isClosed_eq (R.lc _).continuous ((T.lc a).comp (g y)).continuous
  · rw [proAct_of, proAct_of]
    exact h _ _

theorem Iso.proAct (i : Iso T R) (p : ProPath x y) (a : F x) :
    R.proAct p (i.e x a) = i.e y (T.proAct p a) :=
  Map.proAct (g := fun x => i.e x) (fun _ _ => i.commutes) p a

end PathAction

namespace Covering

variable {p : E → X} (hp : IsCoveringMap p)

/-- Profinite paths lift through finite covers with the same
criterion as ordinary paths. -/
theorem proAct_eq_iff [Finite (Pfiber p x)] (γ : ProPath x y)
    (a : Pfiber p x) (b : Pfiber p y) :
    (action hp).proAct γ a = b ↔
      ∃ Γ : ProPath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  constructor
  · induction γ using ProPath.induction
    · erw [show {γ | (action hp).proAct γ a = b → _} =
          {γ | (action hp).proAct γ a ≠ b} ∪
          {γ | γ.cast a.property b.property ∈
            Set.range (ProPath.map ⟨p,hp.continuous⟩)} from
            Set.ext fun _ => imp_iff_not_or]
      exact ((action hp).lc a {b}).isClosed_compl.union
        ((isCompact_range (ProPath.continuous_map _)).isClosed.preimage (ProPath.continuous_cast _ _))
    · intro h
      rw [PathAction.proAct_of, act, monodromy_eq_iff] at h
      obtain ⟨Γ,h⟩ := h
      refine ⟨.of Γ, ?_⟩
      rw [ProPath.map_of, h]
      erw [ProPath.of_cast]
  · rintro ⟨Γ,h⟩
    have hγ : γ = (Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm := by
      rw [h]
      erw [ProPath.cast_cast, ProPath.cast_rfl]
    suffices hLift : ∀ Δ : ProPath a.val b.val,
        (action hp).proAct ((Δ.map ⟨p, hp.continuous⟩).cast a.property.symm b.property.symm) a = b by
      rw [hγ]
      exact hLift Γ
    clear h hγ Γ γ
    intro Γ
    induction Γ using ProPath.induction
    · exact (((action hp).lc a).comp_continuous
        ((ProPath.continuous_cast a.property.symm b.property.symm).comp
          (ProPath.continuous_map (x := a.val) (y := b.val) ⟨p, hp.continuous⟩))).isClosed_fiber b
    · rw [ProPath.map_of, ← ProPath.of_cast, PathAction.proAct_of, act, monodromy_eq_iff]
      rename_i Γ
      refine ⟨Γ, ?_⟩
      erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

/-! Uniqueness via induced action. -/

section
variable {F : E → Type u} (T : PathAction F)

theorem indMap_trans {z : X} (γ : πpath x y) (δ : πpath y z) (b : IndFiber p F x) :
    indMap hp T (γ.trans δ) b = indMap hp T δ (indMap hp T γ b) := by
  obtain ⟨a,i⟩ := b
  rw [indMap_eq hp T
    ((hp.liftPathQuotient γ a).trans (hp.liftPathQuotient δ (hp.monodromy γ a))) _ i,
    T.act_trans]
  · rfl
  · rw [πpath.map_trans, hp.map_liftPathQuotient, hp.map_liftPathQuotient]
    erw [← πpath.cast_trans]

/-- Induced path action. -/
def induced : PathAction (IndFiber p F) where
  act γ :=
    { toFun := indMap hp T γ
      invFun := indMap hp T γ.symm
      left_inv _ := by simp [← indMap_trans]
      right_inv _ := by simp [← indMap_trans] }
  act_trans := indMap_trans hp T

theorem map_induced : T.Map ((induced hp T).pull ⟨p,hp.continuous⟩)
    (fun a i => ⟨⟨a,rfl⟩,i⟩) :=
  fun a b γ => indMap_eq hp T (γ := γ.map ⟨p,hp.continuous⟩) (a := ⟨a,rfl⟩) (b := ⟨b,rfl⟩) γ (by simp)

theorem proAct_induced {a b : E} [Finite (Pfiber p (p a))] [∀ a, Finite (F a)]
    (Γ : ProPath a b) (i : F a) :
    (induced hp T).proAct (Γ.map ⟨p,hp.continuous⟩) ⟨⟨a,rfl⟩,i⟩ =
      ⟨⟨b,rfl⟩,T.proAct Γ i⟩ :=
  (map_induced hp T).proAct_pull _ _

end

theorem proMap_injective (a b : E) [Finite (Pfiber p (p a))] :
    Injective (ProPath.map ⟨p,hp.continuous⟩ : ProPath a b → _) := by
  intro γ δ h
  apply ProPath.ext
  intro A hA T i
  have e := proAct_induced hp T γ i
  rw [h, proAct_induced] at e
  exact congrArg (fun b : IndFiber p (fun _ => A) (p b) => b.2) e.symm

end Covering

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Fields_Automorphism
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Homogeneity of algebraically closed fields

Main results:

* `exists_algHom_tb` and `exists_equiv_tb`: prescribe images on a transcendence basis.
* `exists_extend`: extend a homomorphism from a small subfield to a field automorphism.
* `fixed_iff`: fixed elements under all automorphisms, in characteristic zero.
-/

section
noncomputable section

open Function Set IntermediateField Cardinal

universe u v

namespace OAI.NumberTheory.Transcendence.Fields

variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}

theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : IsTranscendenceBasis F b) :
    ∃ e : E ≃ₐ[F] D, ∀ i, e (a i) = b i := by
  obtain ⟨f, hf⟩ := exists_algHom_tb ha hb.1
  have : IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr : adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_, hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2, acl_eq_self] at hr
  have hs : Surjective f := fun y => hr (show y ∈ (⊤ : IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, hf⟩

theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f, _⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩

variable [IsAlgClosed E]

theorem exists_extend_equiv {B : Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f : K →ₐ[F] B)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he : Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ : E ≃ₐ[F] B, ∀ x : K, σ x = f x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd : Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩ : Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F, fun x => e.commutes x⟩

/-- Extend an embedding from an intermediate field of small transcendence degree
to an automorphism. -/
theorem exists_extend (f : K →ₐ[F] E)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = f x :=
  exists_extend_equiv f h rfl

end OAI.NumberTheory.Transcendence.Fields
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Fields_TopAuto
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Automorphisms of the complex field

The orbit of a transcendental remains uncountable if one restricts to
automorphisms close to the identity (pointwise complex topology).

Proof strategy: by fixing all other transcendence-basis elements we reduce to
transcendence degree one. Given transcendental yₙ → x, choose automorphisms σₙ
sending x to yₙ. The σₙ tend to the identity on F(x); a root bound implies they
converge on its algebraic closure along an ultrafilter, to an automorphism τ.
Thus σₙ τ⁻¹ still send x to yₙ and approach the identity as required. We do not
need a countability assumption even on the base F.

Also, absolute Galois elements lift.
-/

section
noncomputable section

open Set Function IntermediateField Filter Polynomial
open scoped Topology

namespace OAI.NumberTheory.Transcendence


theorem Fields.exists_extend_qbar (σ : GQ) :
    ∃ τ : Gal(ℂ/ℚ), ∀ x : qbar, τ x = σ x := by
  apply Fields.exists_extend (qbar.val.comp σ.toAlgHom)
  left
  rw [trdeg_eq_zero]
  exact Cardinal.aleph0_pos

theorem galRes_surjective : Surjective galRes := by
  intro σ
  obtain ⟨τ, hτ⟩ := Fields.exists_extend_qbar σ
  refine ⟨τ, AlgEquiv.ext fun x => Subtype.ext ?_⟩
  rw [coe_galRes, hτ]

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_GalRel
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois action on paths

We work with complex automorphisms and allow the embedding to move;
this avoids choices of paths for comparisons across embeddings.
The relation `ProPath.GalRel σ p p'` tests, for all finite étale
covers over the source ring, that the profinite paths match by conjugation
on their fibers. We develop its naturality and basic properties.

`ProGalois` is our (to-be-proved) main existence and uniqueness
interface for smooth affine curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Function Filter Topology

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'' : R →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {x'' : Sol ι'' A}
  {σ τ : Gal(ℂ/ℚ)}

theorem Conj.base (h : Conj σ x x') (r : R) : σ (ι r) = ι' r := by
  simpa using h (algebraMap R A r)

theorem Conj.one (x : Sol ι A) : Conj 1 x x := fun _ => rfl

theorem Conj.inv (h : Conj σ x x') : Conj (σ⁻¹) x' x := by
  intro a; rw [← h]; exact σ.symm_apply_apply _

theorem Conj.conj_eq (h : Conj σ x x') :
    Sol.conj σ h.base x = x' := ext h

end Sol
namespace Curves

/-! ## Finite étale algebras -/

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}

namespace FinEt

variable (B : FinEt k A)

theorem lc (x y : Sol ι A) (u : B.Fiber x) :
    IsLocallyConstant (fun p : ProPath x y => B.tr p u) :=
  (B.action ι).lc u

end FinEt

/-! ## Conjugate profinite paths -/

namespace ProPath

/-- A pair of profinite paths whose transports are matched by conjugation.
All fibers here are simply solution sets of finite étale algebras, with
topological monodromy extended continuously. -/
structure GalRel (σ : Gal(ℂ/ℚ)) (p : ProPath x y) (p' : ProPath x' y') : Prop where
  source : Sol.Conj σ x x'
  target : Sol.Conj σ y y'
  tr (B : FinEt k A) {u : B.Fiber x} {u' : B.Fiber x'} :
    Sol.Conj σ u u' → Sol.Conj σ (B.tr p u) (B.tr p' u')

namespace GalRel

variable {p : ProPath x y} {p' : ProPath x' y'}

theorem tr_conj (h : GalRel σ p p') (B : FinEt k A) (u : B.Fiber x) :
    B.tr p' (Sol.conj σ h.source u) = Sol.conj σ h.target (B.tr p u) :=
  Sol.ext fun b => (h.tr B (Sol.Conj.conj σ h.source u) b).symm

theorem one (p : ProPath x y) : GalRel 1 p p := by
  refine ⟨.one x, .one y, fun B u u' e => ?_⟩
  rw [show u = u' from Sol.ext e]
  exact .one _

theorem inv (h : GalRel σ p p') : GalRel (σ⁻¹) p' p := by
  refine ⟨h.source.inv, h.target.inv, fun B u u' e => ?_⟩
  exact (h.tr B (inv_inv σ ▸ e.inv)).inv

theorem refl (hx : Sol.Conj σ x x') : GalRel σ (.refl x) (.refl x') :=
  ⟨hx,hx,by simp⟩

theorem trans {q : ProPath y z} {q' : ProPath y' z'}
    (h : GalRel σ p p') (h' : GalRel σ q q') :
    GalRel σ (p.trans q) (p'.trans q') := by
  refine ⟨h.source,h'.target,fun B u u' e => ?_⟩
  rw [FinEt.tr_trans, FinEt.tr_trans]
  exact h'.tr B (h.tr B e)

end GalRel

end ProPath

class ProGalois : Prop where
  /-- Galois transformation of any profinite path on an affine curve
  exists uniquely. -/
  exists_unique {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι ι' : k →+* ℂ} {x y : Sol ι A} {x' y' : Sol ι' A}
    {σ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃! p' : ProPath x' y', ProPath.GalRel σ p p'

namespace ProPath
variable [ProGalois] [SmoothCurve k A]

theorem GalRel.unique {p : ProPath x y} {p' p'' : ProPath x' y'}
    (h : GalRel σ p p') (h' : GalRel σ p p'') : p' = p'' :=
  (ProGalois.exists_unique h.source h.target p).unique h h'

theorem finite_ext {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) :
    p = q := by
  refine (GalRel.one p).unique ⟨.one x,.one y,fun B u u' e => ?_⟩
  rw [h, show u = u' from Sol.ext e]
  exact .one _

theorem continuous_of_tr {X : Type*} [TopologicalSpace X] {g : X → ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), Continuous fun t => B.tr (g t) u) :
    Continuous g := by
  let r (p : ProPath x y) (B : FinEt k A) (u : B.Fiber x) := B.tr p u
  have hr : Continuous r :=
    continuous_pi (fun B => continuous_pi fun u => (B.lc _ _ u).continuous)
  have he : Injective r :=
    fun _ _ e => finite_ext (fun B u => congrFun (congrFun e B) u)
  exact (hr.isClosedEmbedding he).isEmbedding.continuous_iff.mpr
    (continuous_pi fun B => continuous_pi fun u => h B u)

theorem GalRel.continuous {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel (g t) (p t) (p' t)) (hc : Continuous p)
    (hx : ∀ (B : FinEt k A) (u : B.Fiber x),
      Continuous fun t => Sol.conj (g t) (h t).source u)
    (hy : ∀ (B : FinEt k A) (u : B.Fiber y),
      Continuous fun t => Sol.conj (g t) (h t).target u) :
    Continuous p' := by
  refine continuous_of_tr fun B u' => continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨u,rfl⟩ := (Sol.conj (g t) (h t).source).surjective u'
  apply (hy B (B.tr (p t) u)).continuousAt.congr_of_eventuallyEq
  have : ∀ᶠ s in 𝓝 t, Sol.conj (g s) (h s).source u = Sol.conj (g t) (h t).source u :=
    by simpa [nhds_discrete, tendsto_pure] using (hx B u).tendsto t
  filter_upwards [this, (hc.tendsto t).eventually ((B.lc _ _ u).eventually_eq _)] with s e e'
  rw [← e, (h s).tr_conj, e']

variable (σ)

theorem GalRel.continuous_right {X : Type*} [TopologicalSpace X]
    {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel σ (p t) (p' t)) (hc : Continuous p) :
    Continuous p' := by
  rcases isEmpty_or_nonempty X with _|⟨⟨t⟩⟩
  · exact continuous_of_discreteTopology
  exact GalRel.continuous h hc
    (fun _ u => continuous_const (y := Sol.conj σ (h t).source u))
    (fun _ u => continuous_const (y := Sol.conj σ (h t).target u))

/-- Conjugation action, matching the specified endpoints. -/
def gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') : ProPath x y ≃ₜ ProPath x' y' where
  toFun p := (ProGalois.exists_unique hx hy p).exists.choose
  invFun q := (ProGalois.exists_unique hx.inv hy.inv q).exists.choose
  left_inv p := (ProGalois.exists_unique hx.inv hy.inv _).exists.choose_spec.unique
    ((ProGalois.exists_unique hx hy p).exists.choose_spec.inv)
  right_inv q := (ProGalois.exists_unique hx hy _).exists.choose_spec.unique
    (by simpa only [inv_inv] using (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec.inv)
  continuous_toFun := GalRel.continuous_right _
    (fun p => (ProGalois.exists_unique hx hy p).exists.choose_spec) continuous_id
  continuous_invFun := GalRel.continuous_right _
    (fun q => (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec) continuous_id

theorem galRel (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') (p : ProPath x y) :
    GalRel σ p (gal σ hx hy p) :=
  (ProGalois.exists_unique hx hy p).exists.choose_spec

variable {σ} in
theorem GalRel.gal_eq {p : ProPath x y} {q : ProPath x' y'}
    (h : GalRel σ p q) : gal σ h.source h.target p = q :=
  (galRel ..).unique h

theorem gal_trans (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hz : Sol.Conj σ z z') (p : ProPath x y) (q : ProPath y z) :
    gal σ hx hz (p.trans q) = (gal σ hx hy p).trans (gal σ hy hz q) :=
  (galRel ..).unique ((galRel ..).trans (galRel ..))

end ProPath

end Curves

/-! ## Algebraic endpoints -/

namespace Sol

section

variable {R A T : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing T]

def extend (x : Sol (RingHom.id R) A) (ι : R →+* T) : Sol ι A := x.map ι

@[simp] theorem extend_apply (x : Sol (RingHom.id R) A) (ι : R →+* T) (a) :
    x.extend ι a = ι (x a) := rfl

theorem conj_extend (x : Sol (RingHom.id R) A) {σ : Gal(ℂ/ℚ)} {ι ι' : R →+* ℂ}
    (e : ∀ r, σ (ι r) = ι' r) : Conj σ (x.extend ι) (x.extend ι') :=
  fun a => e (x a)

end

end Sol
namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

/-- Arbitrary extension; formulas do not depend on this choice. -/
def liftGQ (g : GQ) : Gal(ℂ/ℚ) := (galRes_surjective g).choose

@[simp] theorem galRes_liftGQ (g : GQ) : galRes (liftGQ g) = g :=
  (galRes_surjective g).choose_spec

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_TWordsTopology
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficientwise topology on series
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α β R S : Type*} {b c : Bound} {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y]

section
variable [TopologicalSpace R]

instance instTopologicalSpace : TopologicalSpace (Series R α b) := .induced coeff inferInstance

def coeffHomeomorph : Series R α b ≃ₜ (BWord α b → R) where
  __ := coeffEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

theorem continuous_coeff : Continuous (coeff : Series R α b → _) :=
  continuous_induced_dom

@[fun_prop] theorem continuous_get [Zero R] (l : List α) :
    Continuous (fun f : Series R α b => f l) := by
  by_cases h : b.Allows l.length
  · simp only [get, dite_eq_left h]
    exact (continuous_apply _).comp continuous_coeff
  · simp only [apply_long _ h]; exact continuous_const

theorem continuous_iff [Zero R] {f : Y → Series R α b} :
    Continuous f ↔ ∀ l : List α, b.Allows l.length → Continuous (fun y => f y l) := by
  refine ⟨fun h l _ => (continuous_get l).comp h,
    fun h => continuous_induced_rng.mpr (continuous_pi fun w => ?_)⟩
  simpa [Function.comp_def] using h w w.isLe

instance instT2Space [T2Space R] : T2Space (Series R α b) :=
  coeffHomeomorph.symm.t2Space

instance instCompactSpace [CompactSpace R] : CompactSpace (Series R α b) :=
  coeffHomeomorph.symm.compactSpace

instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (Series R α b) :=
  coeffHomeomorph.symm.totallyDisconnectedSpace

instance instDiscreteTopologyTWordsOfFinite [DiscreteTopology R] [Finite α] : DiscreteTopology (TWords R α n) :=
  coeffHomeomorph.symm.discreteTopology

instance instContinuousAdd [Add R] [ContinuousAdd R] : ContinuousAdd (Series R α b) where
  continuous_add := continuous_induced_rng.mpr
    ((continuous_coeff.comp continuous_fst).add (continuous_coeff.comp continuous_snd))

instance instContinuousNeg [Neg R] [ContinuousNeg R] : ContinuousNeg (Series R α b) where
  continuous_neg := continuous_induced_rng.mpr continuous_coeff.neg

instance instIsTopologicalAddGroup [AddCommGroup R] [IsTopologicalAddGroup R] :
    IsTopologicalAddGroup (Series R α b) := ⟨⟩

instance instContinuousSMul [TopologicalSpace S] [SMul S R] [ContinuousSMul S R] :
    ContinuousSMul S (Series R α b) where
  continuous_smul := continuous_induced_rng.mpr
    (continuous_fst.smul (continuous_coeff.comp continuous_snd))

instance instIsTopologicalSemiring [Semiring R] [IsTopologicalSemiring R] :
    IsTopologicalSemiring (Series R α b) where
  continuous_mul := by
    refine continuous_iff.mpr fun l h => ?_
    simp only [mul_apply _ _ h]
    fun_prop

instance instIsTopologicalRing [Ring R] [IsTopologicalRing R] :
    IsTopologicalRing (Series R α b) := ⟨⟩

@[fun_prop] theorem continuous_of :
    Continuous (of : (List α → R) → Series R α b) :=
  continuous_induced_rng.mpr (continuous_pi fun w => continuous_apply w.val)

@[fun_prop] theorem continuous_aug [CommSemiring R] :
    Continuous (aug : Series R α b → R) := continuous_get []

@[fun_prop] theorem continuous_trunc [CommSemiring R] (h : b ≤ c) :
    Continuous (trunc h : Series R α c → _) := continuous_iff.mpr fun l hl => by
  simp only [trunc_apply _ _ hl]
  exact continuous_get _

@[fun_prop] theorem continuous_map [Semiring R] [Semiring S] [TopologicalSpace S]
    {φ : R →+* S} (h : Continuous φ) : Continuous (map φ : Series R α b → _) := by
  rw [continuous_iff]; intro l _
  simp only [map_apply]
  exact h.comp (continuous_get _)

theorem continuous_iff_trunc [CommSemiring R] {f : Y → Series R α b} :
    Continuous f ↔ ∀ n (h : Bound.fin n ≤ b), Continuous (fun y => trunc h (f y)) := by
  refine ⟨fun hf _ h => (continuous_trunc h).comp hf, fun hf =>
    continuous_iff.mpr fun l hl => ?_⟩
  simpa [Function.comp_def] using
    (continuous_get l).comp (hf _ (Bound.fin_le.mpr hl))

theorem continuous_linear_family [Semiring R] [Finite α]
    {M : Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M]
    {f : Y → TWords R α n} (hf : Continuous f)
    (g : Y → TWords R α n →ₗ[R] M)
    (hg : ∀ l : List α, l.length ≤ n → Continuous (fun y => g y (W l))) :
    Continuous (fun y => g y (f y)) := by
  have he y : g y (f y) = ∑ w : Word α n, f y w • g y (W w) := by
    conv_lhs => rw [← sum_W (f y)]
    simp only [map_sum, map_smul]
  simp only [he]
  exact continuous_finsetSum _ fun w _ => ((continuous_get _).comp hf).smul (hg _ w.isLe)

theorem continuous_linear [Semiring R] [Finite α]
    {M : Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M] (g : TWords R α n →ₗ[R] M) :
    Continuous g := continuous_linear_family continuous_id (fun _ => g) (by intros; fun_prop)

section
variable [CommRing R] [IsTopologicalRing R]

theorem continuous_inverse_of_aug_one {f : Y → Series R α b} (hf : Continuous f)
    (ha : ∀ y, aug (f y) = 1) : Continuous (fun y => Ring.inverse (f y)) := by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp [inverse_eq_sum, ha]
  fun_prop

instance instIsTopologicalGroupSubtypeMemSubmonoidPrincipal : IsTopologicalGroup (principal R α b) where
  continuous_inv := continuous_induced_rng.mpr
    (continuous_inverse_of_aug_one continuous_subtype_val (fun y => y.property))

end

instance instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space [CommRing R] [CompactSpace R] [T2Space R] : CompactSpace (principal R α b) :=
  isCompact_iff_compactSpace.mp (isClosed_eq continuous_aug continuous_const).isCompact

end

end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_ProBetti
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.Covering.indMap_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.symm_e _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.trans_e _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Truncated Betti coordinates of profinite paths

For coefficients in **any profinite commutative ring**, the class
of an ordinary path extends to profinite paths, continuously.
Any continuous map of profinite path groupoids (continuity on homs)
therefore induces linear maps on the truncated Betti modules.
This is the linear algebra we need to use Galois actions on paths.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Series Function Matrix

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {w x y z : X}
section
variable {R S α β γ : Type u} {n : ℕ}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [CompactSpace S] [TotallyDisconnectedSpace S]

namespace PathBasis

variable (b : PathBasis X α)

theorem extendable_betti : ProPath.Extendable (b.betti R n : πpath x y → _) := by
  refine ProPath.extendable_of_hom
    ((magnusPrincipal R (.fin n)).comp (b.loops x).toMonoidHom)
    (fun p g => b.betti R n p * g.val) (fun p => continuous_const.mul continuous_subtype_val)
    (fun l p => (b.betti_trans l p).symm)

/-- Betti path classes with profinite coefficients. -/
def proBetti (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ) : ProPath x y → TWords R α n :=
  b.extendable_betti.extension

@[simp] theorem proBetti_of (p : πpath x y) :
    b.proBetti R n (.of p) = b.betti R n p := b.extendable_betti.extension_of _

@[fun_prop] theorem continuous_proBetti :
    Continuous (b.proBetti R n : ProPath x y → _) :=
  b.extendable_betti.continuous_extension

@[simp] theorem proBetti_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    b.proBetti R n (p.cast h k) = b.proBetti R n p := by subst_vars; rfl

@[simp] theorem aug_proBetti (p : ProPath x y) : aug (b.proBetti R n p) = 1 := by
  induction p using ProPath.induction
  · exact isClosed_eq (by fun_prop) continuous_const
  · simp

@[simp] theorem proBetti_refl (x : X) : b.proBetti R n (.refl x) = 1 := by
  rw [← ProPath.of_refl, proBetti_of, betti_refl]

@[simp] theorem proBetti_trans (p : ProPath x y) (q : ProPath y z) :
    b.proBetti R n (p.trans q) = b.proBetti R n q * b.proBetti R n p := by
  induction p, q using ProPath.induction₂
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← ProPath.of_trans, proBetti_of, proBetti_of, proBetti_of, betti_trans]

theorem map_proBetti {φ : R →+* S} (h : Continuous φ) (p : ProPath x y) :
    Series.map φ (b.proBetti R n p) = b.proBetti S n p := by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_map h).comp b.continuous_proBetti)
      b.continuous_proBetti
  · simp

@[simp] theorem trunc_proBetti {m : ℕ} (h : Bound.fin m ≤ .fin n) (p : ProPath x y) :
    trunc h (b.proBetti R n p) = b.proBetti R m p := by
  induction p using ProPath.induction
  · exact isClosed_eq (by fun_prop) b.continuous_proBetti
  · simp

theorem range_proBetti :
    Set.range (b.proBetti R n : ProPath x y → _) =
      closure (Set.range (b.betti R n : πpath x y → _)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p using ProPath.induction
    · exact isClosed_closure.preimage b.continuous_proBetti
    · exact subset_closure ⟨_, (b.proBetti_of _).symm⟩
  · exact closure_minimal (by rintro _ ⟨p,rfl⟩; exact ⟨_, b.proBetti_of p⟩)
      (isCompact_range b.continuous_proBetti).isClosed

variable [Finite α]

theorem range_proBetti_of_finite [Finite R] :
    Set.range (b.proBetti R n : ProPath x y → _) =
      Set.range (b.betti R n : πpath x y → _) := by
  rw [range_proBetti, (Set.toFinite _).isClosed.closure_eq]

theorem exists_betti_eq [Finite R] (p : ProPath x y) :
    ∃ q : πpath x y, b.betti R n q = b.proBetti R n p :=
  show b.proBetti R n p ∈ Set.range (b.betti R n : πpath x y → _) from
    b.range_proBetti_of_finite.subset (Set.mem_range_self p)

theorem matrix_ext_pro (x y : X) {ι : Type*} {A B : Matrix ι (Word α n) R}
    (h : ∀ p : ProPath x y,
      A *ᵥ (b.proBetti R n p).coeff = B *ᵥ (b.proBetti R n p).coeff) : A = B :=
  b.matrix_ext x y (fun p => by simpa using h (.of p))

variable [DecidableEq α]

theorem gl_ext_pro (x y : X) {A B : GL (Word α n) R}
    (h : ∀ p : ProPath x y,
      A.val *ᵥ (b.proBetti R n p).coeff = B.val *ᵥ (b.proBetti R n p).coeff) : A = B :=
  Units.ext (b.matrix_ext_pro x y h)

end PathBasis

/-! ## Maps between profinite path groupoids -/

/-- Map of profinite path groupoids, continuous on paths. -/
@[ext]
structure ProPathMap (f : X → Y) where
  map {x y : X} : ProPath x y → ProPath (f x) (f y)
  map_trans {x y z : X} (p : ProPath x y) (q : ProPath y z) :
    map (p.trans q) = (map p).trans (map q)
  continuous_map {x y : X} : Continuous (map (x := x) (y := y))

attribute [simp] ProPathMap.map_trans
attribute [fun_prop] ProPathMap.continuous_map

variable {f : X → Y} {g : Y → Z}

namespace ProPathMap
variable (F : ProPathMap f)

@[simp] theorem map_refl (x : X) : F.map (.refl x) = .refl (f x) := by
  apply (ProPath.trans_left_cancel_iff (F.map (.refl x)) ..).mp
  rw [← map_trans]
  simp

@[simp] theorem map_symm (p : ProPath x y) : F.map p.symm = (F.map p).symm := by
  apply (ProPath.trans_left_cancel_iff (F.map p) ..).mp
  rw [← map_trans]
  simp

@[simp] theorem map_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    F.map (p.cast h k) = (F.map p).cast (congrArg f h) (congrArg f k) := by subst_vars; rfl

def comp (G : ProPathMap g) (F : ProPathMap f) : ProPathMap (g ∘ f) where
  map p := G.map (F.map p)
  map_trans := by simp
  continuous_map := G.continuous_map.comp F.continuous_map

@[simp] theorem comp_map (G : ProPathMap g) (p : ProPath x y) :
    (G.comp F).map p = G.map (F.map p) := rfl

def ofContinuousMap (f : C(X,Y)) : ProPathMap f where
  map := ProPath.map f
  map_trans := ProPath.map_trans f
  continuous_map := ProPath.continuous_map f

@[simp] theorem ofContinuousMap_map (f : C(X,Y)) (p : ProPath x y) :
    (ofContinuousMap f).map p = p.map f := rfl

end ProPathMap

namespace PathBasis

variable (b : PathBasis X α)

/-- Pull back profinite Betti classes to a multiplicative series. -/
def proPull (b' : PathBasis Y β) (R : Type u) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (F : ProPathMap f) : PathSeries X R β n where
  app p := b'.proBetti R n (F.map (.of p))
  aug_app := by simp
  app_trans := by simp

@[simp] theorem proPull_app (b' : PathBasis Y β) (F : ProPathMap f) (p : πpath x y) :
    (b'.proPull R n F).app p = b'.proBetti R n (F.map (.of p)) := rfl

variable [Finite α]

/-- Induced linear map in Betti coordinates. -/
def proPush (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (b' : PathBasis Y β) (F : ProPathMap f) (x y : X) :
    TWords R α n →ₗ[R] TWords R β n :=
  b.lift (b'.proPull R n F) x y

section
variable (b' : PathBasis Y β) (F : ProPathMap f)

@[simp] theorem proPush_proBetti (p : ProPath x y) :
    b.proPush R n b' F x y (b.proBetti R n p) =
      b'.proBetti R n (F.map p) := by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_linear _).comp b.continuous_proBetti) (by fun_prop)
  · rw [proBetti_of, proPush, lift_betti, proPull_app]

@[simp] theorem proPush_betti (p : πpath x y) :
    b.proPush R n b' F x y (b.betti R n p) =
      b'.proBetti R n (F.map (.of p)) := by simp [proPush]

@[simp] theorem proPush_one (x : X) : b.proPush R n b' F x x 1 = 1 := by
  simp [proPush]

@[simp] theorem aug_proPush (x y : X) (u : TWords R α n) :
    aug (b.proPush R n b' F x y u) = aug u :=
  b.aug_lift ..

variable [Finite β]

theorem proPush_surjective (hs : Surjective (F.map (x := x) (y := y))) :
    Surjective (b.proPush R n b' F x y) := by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q,hq⟩ := hs (.of p)
    exact ⟨b.proBetti R n q, by rw [proPush_proBetti, hq, proBetti_of]⟩

end

theorem proPush_bijective (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    Bijective (b.proPush R n b' F x y) :=
  OrzechProperty.bijective_of_surjective_of_injective .id _ injective_id
    (b.proPush_surjective b' F hs)

variable [DecidableEq α]

/-- Matrix of the induced map (when invertible). -/
def proPushGL (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    GL (Word α n) R :=
  ((isUnit_toMatrix _).mpr (b.proPush_bijective b' F hs)).unit

section
variable (b' : PathBasis Y α) (F : ProPathMap f)
  (hs : Surjective (F.map (x := x) (y := y)))

theorem proPushGL_mulVec (u : TWords R α n) :
    (b.proPushGL R n b' F hs).val *ᵥ u.coeff = (b.proPush R n b' F x y u).coeff :=
  toMatrix_mulVec _ _

theorem proPushGL_proBetti (p : ProPath x y) :
    (b.proPushGL R n b' F hs).val *ᵥ (b.proBetti R n p).coeff =
      (b'.proBetti R n (F.map p)).coeff := by
  rw [proPushGL_mulVec, proPush_proBetti]

end

/-! ## Continuity of matrix families -/

end PathBasis
end

/-! ## The image of paths -/

variable {R S α β : Type u} [CommRing R] [CommRing S] {n : ℕ}

namespace Series

/-- Group of actual Betti path labels, within the principal units. -/
def magnusImage (R α : Type*) [CommRing R] (n : ℕ) : Submonoid (TWords R α n) :=
  MonoidHom.mrange (magnus R (.fin n))

@[simp] theorem magnus_mem (g : FreeGroup α) :
    magnus R (.fin n) g ∈ magnusImage R α n := ⟨g, rfl⟩

theorem magnusImage_le : magnusImage R α n ≤ principal R α (.fin n) := by
  rintro _ ⟨g,rfl⟩
  exact aug_magnus _

@[simp] theorem aug_magnusImage (a : magnusImage R α n) : aug a.val = 1 :=
  magnusImage_le a.property

theorem isUnit_magnusImage (a : magnusImage R α n) : IsUnit a.val :=
  isUnit_of_aug_one (aug_magnusImage a)

theorem inverse_mem_magnusImage {a : TWords R α n} (ha : a ∈ magnusImage R α n) :
    Ring.inverse a ∈ magnusImage R α n := by
  obtain ⟨g,rfl⟩ := ha
  exact ⟨g⁻¹, congrArg Subtype.val (map_inv (magnusPrincipal R (.fin n)) g)⟩

instance instGroupSubtypeTWordsMemSubmonoidMagnusImage : Group (magnusImage R α n) where
  inv a := ⟨Ring.inverse a.val, inverse_mem_magnusImage a.property⟩
  inv_mul_cancel a := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_magnusImage a))

@[simp] theorem coe_magnusImage_inv (a : magnusImage R α n) :
    (a⁻¹).val = Ring.inverse a.val := rfl

theorem map_mem_magnusImage (φ : R →+* S) {a : TWords R α n}
    (ha : a ∈ magnusImage R α n) : map φ a ∈ magnusImage S α n := by
  obtain ⟨g,rfl⟩ := ha
  simp

def mapImage (φ : R →+* S) : magnusImage R α n →* magnusImage S α n where
  toFun a := ⟨map φ a.val, map_mem_magnusImage φ a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)

@[simp] theorem coe_mapImage (φ : R →+* S) (a : magnusImage R α n) :
    (mapImage φ a).val = map φ a.val := rfl

end Series

namespace PathBasis

variable (b : PathBasis X α)

@[simp] theorem betti_mem (p : πpath x y) :
    b.betti R n p ∈ magnusImage R α n :=
  magnus_mem _

/-- Betti label in the image group. -/
def bettiLabel (R : Type u) [CommRing R] (n : ℕ) (p : πpath x y) :
    magnusImage R α n := ⟨_, b.betti_mem p⟩

@[simp] theorem coe_bettiLabel (p : πpath x y) :
    (b.bettiLabel R n p).val = b.betti R n p := rfl

@[simp] theorem bettiLabel_trans (p : πpath x y) (q : πpath y z) :
    b.bettiLabel R n (p.trans q) = b.bettiLabel R n q * b.bettiLabel R n p :=
  Subtype.ext (b.betti_trans p q)

@[simp] theorem bettiLabel_refl (x : X) : b.bettiLabel R n (.refl x) = 1 :=
  Subtype.ext (b.betti_refl x)

@[simp] theorem bettiLabel_symm (p : πpath x y) :
    b.bettiLabel R n p.symm = (b.bettiLabel R n p)⁻¹ :=
  Subtype.ext (b.betti_symm _)

@[simp] theorem mapImage_bettiLabel (φ : R →+* S) (p : πpath x y) :
    mapImage φ (b.bettiLabel R n p) = b.bettiLabel S n p :=
  Subtype.ext (b.map_betti φ _)

/-- Path action defining the connected cover of Betti labels. -/
def bettiAction (R : Type u) [CommRing R] (n : ℕ) :
    PathAction (fun _ : X => magnusImage R α n) where
  act p := Equiv.mulLeft (b.bettiLabel R n p)
  act_trans p q a := by simp

@[simp] theorem bettiAction_act (p : πpath x y) (a : magnusImage R α n) :
    (b.bettiAction R n).act p a = b.bettiLabel R n p * a := rfl

variable [Finite α] [Finite R] [TopologicalSpace R] [DiscreteTopology R]

@[simp] theorem proBetti_mem (p : ProPath x y) :
    b.proBetti R n p ∈ magnusImage R α n := by
  obtain ⟨q,h⟩ := b.exists_betti_eq (R := R) (n := n) p
  rw [← h]
  exact b.betti_mem q

def proLabel (R : Type u) [CommRing R] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
    (n : ℕ) (p : ProPath x y) : magnusImage R α n :=
  ⟨_, b.proBetti_mem p⟩

@[simp] theorem coe_proLabel (p : ProPath x y) :
    (b.proLabel R n p).val = b.proBetti R n p := rfl

@[fun_prop] theorem continuous_proLabel :
    Continuous (b.proLabel R n : ProPath x y → _) :=
  b.continuous_proBetti.subtype_mk _

@[simp] theorem proLabel_of (p : πpath x y) :
    b.proLabel R n (.of p) = b.bettiLabel R n p :=
  Subtype.ext (b.proBetti_of p)

@[simp] theorem proLabel_trans (p : ProPath x y) (q : ProPath y z) :
    b.proLabel R n (p.trans q) = b.proLabel R n q * b.proLabel R n p :=
  Subtype.ext (b.proBetti_trans p q)

@[simp] theorem proLabel_refl (x : X) : b.proLabel R n (.refl x) = 1 :=
  Subtype.ext (b.proBetti_refl x)

@[simp] theorem mapImage_proLabel [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (φ : R →+* S) (p : ProPath x y) :
    mapImage φ (b.proLabel R n p) = b.proLabel S n p :=
  Subtype.ext (b.map_proBetti continuous_of_discreteTopology p)

@[simp] theorem bettiAction_proAct (p : ProPath x y) (a : magnusImage R α n) :
    (b.bettiAction R n).proAct p a = b.proLabel R n p * a := by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.bettiAction R n).lc a).continuous (by fun_prop)
  · simp

end PathBasis

namespace Series

variable [Finite α] [DecidableEq α]

/-- Left multiplication matrix of a principal unit. -/
def principalGL : principal R α (.fin n) →* GL (Word α n) R :=
  MonoidHom.toHomUnits
    (leftMatrix.toMonoidHom.comp (principal R α (.fin n)).subtype)

/-- Left multiplication matrix of a Betti label. -/
def labelGL : magnusImage R α n →* GL (Word α n) R :=
  principalGL.comp (Submonoid.inclusion magnusImage_le)

@[simp] theorem map_labelGL (φ : R →+* S) (a : magnusImage R α n) :
    GeneralLinearGroup.map φ (labelGL a) = labelGL (mapImage φ a) :=
  Units.ext (map_leftMatrix _ _)

end Series

namespace PathBasis

variable [Finite α] [DecidableEq α] (b : PathBasis X α)

theorem transportGL_same_eq (a : X) (p : πpath x y) :
    b.transportGL R n b a p = labelGL (b.bettiLabel R n p) :=
  Units.ext (b.transportGL_same a p)

/-- The regular action on GL via Betti labels. -/
def glAction (R : Type u) [CommRing R] (n : ℕ) :
    PathAction (fun _ : X => GL (Word α n) R) where
  act p := Equiv.mulLeft (labelGL (b.bettiLabel R n p))
  act_trans p q g := by
    change labelGL _ * g = _
    rw [bettiLabel_trans, map_mul, mul_assoc]
    rfl

@[simp] theorem glAction_act (p : πpath x y) (g : GL (Word α n) R) :
    (b.glAction R n).act p g = labelGL (b.bettiLabel R n p) * g := rfl

variable [Finite R] [TopologicalSpace R] [DiscreteTopology R]

@[simp] theorem glAction_proAct (p : ProPath x y) (g : GL (Word α n) R) :
    (b.glAction R n).proAct p g = labelGL (b.proLabel R n p) * g := by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.glAction R n).lc g).continuous
      ((show Continuous (fun a => labelGL a * g) from
        continuous_of_discreteTopology).comp b.continuous_proLabel)
  · simp

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_GalMatrix
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois matrices in path bases

Betti coordinates send conjugate paths into one another via matrices over
the profinite integers. We define them by this characterization, using
dummy values in the bad case so the definitions have no dependency on proofs.
All the results are genuine under `ProGalois` (an assembly node).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Filter Topology
open Series Matrix

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' ι'' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {α β : Type} [Finite α] [DecidableEq α]

def ProPathMap.gal [ProGalois] [SmoothCurve k A]
    (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) :
    ProPathMap (Sol.conj (A := A) σ e) where
  map {_ _} := ProPath.gal σ (.conj σ e _) (.conj σ e _)
  map_trans _ _ := ProPath.gal_trans ..
  continuous_map := (ProPath.gal ..).continuous

namespace PathBasis

variable (b : PathBasis (Sol ι A) α) (n : ℕ) (b' : PathBasis (Sol ι' A) α)
  (x y : Sol ι A) (x' y' : Sol ι' A)

def IsGalMatrix (σ : Gal(ℂ/ℚ)) (M : GL (Word α n) ZHat) : Prop :=
  Sol.Conj σ x x' ∧ Sol.Conj σ y y' ∧
  ∀ (p : ProPath x y) (p' : ProPath x' y'), ProPath.GalRel σ p p' →
    M.val *ᵥ (b.proBetti ZHat n p).coeff = (b'.proBetti ZHat n p').coeff

/-- Galois matrix sending paths from `x` to `y` to their
conjugates from `x'` to `y'`. -/
def galMatrix (σ : Gal(ℂ/ℚ)) : GL (Word α n) ZHat := by
  classical
  exact if h : ∃! M, b.IsGalMatrix n b' x y x' y' σ M then h.exists.choose else 1

variable {x y x' y'} [ProGalois] [SmoothCurve k A]

variable {b b' n} in
theorem IsGalMatrix.unique {M N}
    (h : b.IsGalMatrix n b' x y x' y' σ M)
    (k : b.IsGalMatrix n b' x y x' y' σ N) : M = N :=
  b.gl_ext_pro x y fun p =>
    let r := ProPath.galRel σ h.1 h.2.1 p
    (h.2.2 _ _ r).trans (k.2.2 _ _ r).symm

variable {b b' n} in
theorem IsGalMatrix.eq {M}
    (h : b.IsGalMatrix n b' x y x' y' σ M) :
    b.galMatrix n b' x y x' y' σ = M := by
  have e : ∃! N, b.IsGalMatrix n b' x y x' y' σ N := ⟨_,h,fun _ k => k.unique h⟩
  rw [galMatrix,dite_eq_left e]
  exact e.exists.choose_spec.unique h

theorem gal_map_surjective (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) (x y : Sol ι A) :
    Surjective ((ProPathMap.gal σ e).map (x := x) (y := y)) :=
  (ProPath.gal ..).surjective

theorem isGalMatrix_proPush (σ : Gal(ℂ/ℚ)) (hx : Sol.Conj σ x x')
    (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ
      (b.proPushGL ZHat n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y)) := by
  have e := hx.base
  have ex : x' = Sol.conj σ e x := hx.conj_eq.symm
  have ey : y' = Sol.conj σ e y := hy.conj_eq.symm
  subst x' y'
  refine ⟨hx,hy,fun p p' h => ?_⟩
  rw [proPushGL_proBetti, ← h.gal_eq]
  rfl

theorem isGalMatrix (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ (b.galMatrix n b' x y x' y' σ) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]
  exact b.isGalMatrix_proPush n b' σ hx hy

theorem galMatrix_proBetti {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' x y x' y' σ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b'.proBetti ZHat n p').coeff :=
  (b.isGalMatrix n b' h.source h.target).2.2 p p' h

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]

theorem map_galMatrix_proBetti {φ : ZHat →+* R} (hc : Continuous φ)
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti R n p).coeff =
      (b'.proBetti R n p').coeff := by
  rw [← b.map_proBetti hc, ← b'.map_proBetti hc]
  have e (u : TWords ZHat α n) : (Series.map φ u).coeff = φ ∘ u.coeff := by
    funext i; simp
  rw [e,e]
  funext i
  exact (φ.map_mulVec _ (b.proBetti ZHat n p).coeff i).symm.trans
    (congrArg φ (congrFun (b.galMatrix_proBetti n b' h) i))

theorem mod_galMatrix_proBetti (m : ℕ) [NeZero m]
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti (ZMod m) n p).coeff =
      (b'.proBetti (ZMod m) n p').coeff :=
  b.map_galMatrix_proBetti n b' (ZHat.continuous_mod m) h

@[simp] theorem galMatrix_one (x y : Sol ι A) :
    b.galMatrix n b x y x y 1 = 1 :=
  b.gl_ext_pro x y (fun p => (b.galMatrix_proBetti n b (.one p)).trans (by simp))

end PathBasis
end

/-! ## Absolute Galois action for rational endpoints -/

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Route
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multi-embedding route

Common setup for arcs physically realized by paths on the curve.
We specify frames at a number of complex embeddings, and a compatibility
of this setup with transition data.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Curves Matrix KaehlerDifferential

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L} {n : ℕ}

def revLen (w : Word α n) : ℕ := n - w.val.length

/-- Frames at a family of embeddings, obeying weak approximation. -/
structure Family (A : Cover L) (α V : Type) where
  /-- Ambient field for weak approximation. -/
  H : Type
  [field : Field H]
  f : k →+* H
  σ : V → (H →+* ℂ)
  ι : V → (k →+* ℂ)
  restrict (v) (e : k) : σ v (f e) = ι v e
  dense : DenseRange (fun e v => σ v e)
  ω : α → Ω[A⁄k]
  basis : IsFormBasis ω
  b : ∀ v, PathBasis (A.Pt (ι v)) α
  a : Sol (RingHom.id k) A

attribute [instance] Family.field

namespace Family

variable (F : Family A α V) [Finite α] [DecidableEq α]

def p (n : ℕ) (v : V) (z : Sol (RingHom.id k) A) :=
  (F.b v).compGL F.ω n (F.a.extend (F.ι v)) (z.extend _)

/-- Transport along a path in Betti coordinates. -/
def transport (n : ℕ) (v : V) {x y : A.Pt (F.ι v)} (q : πpath x y) :=
  (F.b v).transportGL ℤ n (F.b v) (F.a.extend (F.ι v)) q

/-- Modular orientation. -/
def o (n : ℕ) (v v' : V) (τ : GQ) (z : Sol (RingHom.id k) A) (m : ℕ) [NeZero m] :=
  GeneralLinearGroup.map (ZHat.mod m)
    ((F.b v).galMatrix n (F.b v') (F.a.extend (F.ι v)) (z.extend _)
      (F.a.extend (F.ι v')) (z.extend _) (liftGQ τ))

structure Reads (v v' : V) (τ : GQ) (z : Sol (RingHom.id k) A)
    (e : Endpoint (Word α n)) : Prop where
  period : e.period τ = F.p n v' z
  orient (m : ℕ) [NeZero m] : e.orient τ m = F.o n v v' τ z m

/-- A family of paths realizing a transition. -/
structure Route (t : Transition (Word α n)) where
  x : Sol (RingHom.id k) A
  y : Sol (RingHom.id k) A
  γ : ∀ v, πpath (x.extend (F.ι v)) (y.extend _)
  /-- High embedding of the ambient field. -/
  r : F.H →+* qbar
  mem (e) : (r e : ℂ) ∈ t.K
  delta : t.delta = r (F.f (A.z x)) - r (F.f (A.z y))
  grade : t.grade = revLen
  low : GQ → V
  commute {τ} : t.valid τ → ∀ e, emb τ (r e) = F.σ (low τ) e
  high : V
  valid (g : GK t.K) : t.valid g
  low_gk (g : GK t.K) : low g = high
  src {τ} : t.valid τ → F.Reads high (low τ) τ x t.src
  dst {τ} : t.valid τ → F.Reads high (low τ) τ y t.dst
  target : t.target = F.transport n high (γ high)
  moves {τ} : t.valid τ →
    ∀ q : πpath (x.extend (F.ι (low τ))) (y.extend _),
      F.transport n (low τ) q ∈ t.moves τ

variable {F} {t : Transition (Word α n)} (R : F.Route t)

namespace Route

def ρ : k →+* qbar := R.r.comp F.f

theorem ρ_mem (e) : (R.ρ e : ℂ) ∈ t.K := R.mem _

@[simp] theorem low_one : R.low 1 = R.high := R.low_gk 1

theorem commute_low {τ} (h : t.valid τ) (e : k) :
    emb τ (R.ρ e) = F.ι (R.low τ) e :=
  (R.commute h _).trans (F.restrict ..)

theorem commute_high (e : k) : (R.ρ e : ℂ) = F.ι R.high e := by
  rw [← R.low_one]
  exact R.commute_low (R.valid 1) e

end Route
end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Cyclic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unit vector in truncated path coordinates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Curves Matrix Curves.Series

variable (α : Type) [Finite α] [DecidableEq α]

def nilVec (n : ℕ) : Word α n → ℤ :=
  (1 : TWords ℤ α n).coeff

omit [Finite α] [DecidableEq α] in
lemma nilVec_cast (n : ℕ) (R : Type) [CommRing R] :
    (fun i => (nilVec α n i : R)) = (1 : TWords R α n).coeff := by
  ext i
  simp [nilVec]

namespace Family

variable {α} {k V : Type} [Field k] {L : Line k} {A : Cover L}
variable (F : Family A α V) (n : ℕ) (v : V)

lemma span (x y : A.Pt (F.ι v)) :
    Submodule.span ℤ (Set.range fun q : πpath x y =>
      (F.transport n v q).val *ᵥ nilVec α n) = ⊤ := by
  simp only [transport, PathBasis.transportGL_same, nilVec, leftMatrix_mulVec, mul_one]
  exact (F.b v).span_betti_coeff ..

lemma o_fixed [ProGalois] (v' : V) (τ : GQ)
    (h : ∀ r, liftGQ τ (F.ι v r) = F.ι v' r) (m : ℕ) [NeZero m] :
    (F.o n v v' τ F.a m).val *ᵥ (fun i => (nilVec α n i : ZMod m)) =
      fun i => (nilVec α n i : ZMod m) := by
  rw [nilVec_cast, o]
  simpa using (F.b v).mod_galMatrix_proBetti n (F.b v') m (.refl (F.a.conj_extend h))

lemma p_fixed [Curves.Perfect] [CurveTopo] :
    (F.p n v F.a).val *ᵥ (fun i => (nilVec α n i : ℂ)) =
      fun i => (nilVec α n i : ℂ) := by
  rw [nilVec_cast, p]
  let : IsAnalyticCurve (A.Pt (F.ι v)) := analyticCurve
  simpa [regularHolonomy] using (F.b v).compGL_betti F.basis n (.refl (F.a.extend (F.ι v)))

end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Route
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices routing blocks

`route f A` applies `A i` to block `i` and sends the result into
block `f i`. This generalizes `blockDiagonal`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker

variable {m n p q ι κ τ R S : Type*}

section Mul

variable [NonUnitalNonAssocSemiring R] [Fintype κ] [Fintype m] [DecidableEq κ]
variable (f : ι → κ) (A : ι → Matrix m n R)

theorem blockAt_mul_route (B : Matrix (p × τ) (m × κ) R) (l i) :
    blockAt (B * route f A) l i = blockAt B l (f i) * A i := by
  rw [blockAt_mul, Finset.sum_eq_single (f i)]
  · rw [blockAt_route, ite_eq_left rfl]
  · intro j _ hj
    rw [blockAt_route, ite_eq_right hj, Matrix.mul_zero]
  · simp

theorem route_mul [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R) :
    route g B * route f A = route (g ∘ f) (fun i => B (f i) * A i) := by
  refine block_ext fun l i => ?_
  rw [blockAt_mul_route, blockAt_route, blockAt_route, Function.comp_apply]
  split_ifs
  · rfl
  · exact Matrix.zero_mul _

end Mul

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Display
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing systems in varying coordinates

Convenient constructors for analytic continuation systems: chart the
slots (fixed register) by varying finite alphabets (e.g. fibres of a
cover); in these coordinates the transport may be simpler, e.g. given
by wreath product matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Matrix MatrixApprox
open scoped Kronecker

variable {A : Finset ℂ}

/-- A changeable display. -/
structure Display (ι : U A → Type*) (S : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  move {x y : U A} : πpath x y → Matrix (ι y) (ι x) ℂ

namespace Display

variable {ι : U A → Type*} {S : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (D : Display ι S)

abbrev write (x) := (D.chart x).mat
abbrev read (x) := (D.chart x).inv

variable {H H' : Type*} {x y : U A}

/-- Write selected columns. -/
def ins (r : H → ι x) : Matrix S H ℂ := (D.write x).submatrix id r

/-- Read selected rows. -/
def out (r : H → ι x) : Matrix H S ℂ := (D.read x).submatrix r id

variable [∀ x, DecidableEq (ι x)]

structure Sound : Prop where
  refl (x : U A) : D.move (.refl x) = 1
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    D.move (p.trans q) = D.move q * D.move p
  analytic (x : U A) (i j) : AnalyticAt ℂ (fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i j) (x : ℂ)

end Display

/-! ## Wreath product displays -/

structure Wreath (ι : U A → Type*) (S J : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  act {x y : U A} : πpath x y → (ι x ≃ ι y)
  block {x y : U A} : πpath x y → ι x → Matrix J J ℂ

namespace Wreath

variable {ι : U A → Type*} {S J : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (W : Wreath ι S J) {x y : U A} [Fintype J] [DecidableEq J]

structure Sound : Prop where
  refl (x : U A) : W.act (.refl x) = .refl _
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    W.act (p.trans q) = (W.act p).trans (W.act q)
  refl_block (x : U A) (i) : W.block (.refl x) i = 1
  trans_block {x y z : U A} (p : πpath x y) (q : πpath y z) (i) :
    W.block (p.trans q) i = W.block q (W.act p i) * W.block p i
  analytic_chart (x : U A) (s i) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) i)) (x : ℂ)
  analytic_block (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    W.block (direct x (toU _ z)) i a b) (x : ℂ)
  analytic_chart_rev (x : U A) (i s) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) i) s) (x : ℂ)
  analytic_block_rev (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    let p := direct x (toU _ z)
    W.block p.symm (W.act p i) a b) (x : ℂ)

variable [∀ x, DecidableEq (ι x)]

def display : Display (fun x => ι x × J) (S × J) where
  chart x := (W.chart x).kronecker (.refl ℂ J)
  move p := (route (W.act p) (W.block p)).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)

omit [DecidableEq J] in
lemma move_apply (p : πpath x y) (i j) :
    W.display.move p i j =
      if i.1 = W.act p j.1 then W.block p j.1 i.2 j.2 else 0 :=
  rfl

lemma write_def (x : U A) : W.display.write x = (W.chart x).mat ⊗ₖ 1 := by
  simp [Display.write, display]

lemma write_move_apply (p : πpath x y) (i j) :
    (W.display.write y * W.display.move p) i j =
      (W.chart y).mat i.1 (W.act p j.1) * W.block p j.1 i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, write_def]
  simp [W.move_apply, one_apply]

namespace Sound
variable {W} (h : W.Sound)
include h

lemma display : W.display.Sound where
  refl x := by
    simp only [Wreath.display, h.refl, Equiv.coe_refl]
    rw [show W.block (.refl x) = _ from funext (h.refl_block x)]
    rw [route_one, submatrix_one_equiv]
  trans p q := by
    simp only [Wreath.display]
    rw [submatrix_mul_equiv, route_mul, h.trans,
      show W.block (p.trans q) = _ from funext (h.trans_block p q)]
    rfl
  analytic x i j := by
    simp_rw [W.write_move_apply]
    exact (h.analytic_chart x _ _).mul (h.analytic_block x _ _ _)

end Sound

end Wreath

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Localization_Geometry
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short paths — basic lemmas

Cores exhaust the punctured plane. Short paths are monotone in both
parameters (for positive radius); every path class is short with
some parameters; can certify by relative motion over subintervals.
-/

noncomputable section

open Set Filter Path.Homotopic.Quotient Metric
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ} {R S X : ℝ}

/-! ## Basic geometry parameter -/

/-! ## Cores -/

variable {x y z : U A}

@[simp] lemma mem_core : x ∈ core A R ↔ InCore R x := .rfl

/-! ## Edges -/

/-- An open convex region centered at x and containing every edge
neighbor of x. (All of ℂ if A is empty.) -/
@[expose] def bubble (x : U A) : Set ℂ :=
  ⋂ a ∈ A, ball (x : ℂ) (dist (x : ℂ) a)

/-! ## Short paths -/

/-! Inclusion of punctured lines -/

/-! ## A relative motion criterion -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_System
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport estimates and analyticity

Basic lemmas on systems in the continuation theorem:
transport depends analytically on the endpoints,
and its norm is bounded in terms of path length.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

variable {A : Finset ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace System

open Path.Homotopic.Quotient

variable (s : System A ι) {x y z : U A} {R : ℝ}

/-- Local frame `x` to variable point. -/
def forward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct x (toU A w))

/-- Local frame variable point to `x`. -/
def backward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct (toU A w) x)

@[simp] theorem forward_coe (x y : U A) : s.forward x y = s.T (direct x y) := by
  rw [forward, toU_coe]

@[simp] theorem backward_coe (x y : U A) : s.backward x y = s.T (direct y x) := by
  rw [backward, toU_coe]

end System

/-! ## Chains -/

open Path.Homotopic.Quotient

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Tracing
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracing

A fixed path class admits fine chains in any dense subset containing
the endpoints (and in a fixed core). Also simultaneous version for
finitely many path classes and a jointly dense parametrization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Path.Homotopic.Quotient Kernel Filter Set
open scoped unitInterval

variable {A : Finset ℂ} {x y : U A} {t : ℕ}

/-- The direct-step path along a chain matches a specified path class. -/
def Traces (p : πpath x y) (t : ℕ) (z : ℕ → U A) : Prop :=
  ∃ (hx : z 0 = x) (hy : z t = y), path t z = p.cast hx hy

/-! ## Sampling a path -/

/-! ## Perturbation -/

/-! ## Simultaneous tracing -/

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Preparation
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing an arc

Intermediate packet. Before invoking the analytic continuation theorem,
we do geometry and arithmetic once for each number of sheets. We prepare
this much data:

* slot alphabet and endpoint gauges (power series), over qbar;
* over ℂ, for the embeddings of interest, a terrain: a finite cover of the
  punctured plane at the level of path actions, with local system, and
  displaying charts in slot coordinates; tags across a fiber on each end;
* match gauges with chart Taylor series and (tag-to-tag) transports with
  simultaneous updates.

Everything is subject to bounds, but the gears of approximation (jet
lengths, localization parameters, tests by possibly large-degree representations)
can wait until **after** this step.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (log exp)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ}

/-- A path local system in a wreath product, given with gauges, and
moderate growth. `C` a constant, `H` an intercept for the gauges only. -/
structure Terrain (ι : Type) [DecidableEq ι] [Fintype ι]
    (S : Type) [Fintype S] (A : Finset ℂ) where
  F : U A → Type
  [fin : ∀ x, Fintype (F x)]
  chart (x) : Coord S (F x) ℂ
  act {x y : U A} : πpath x y → F x ≃ F y
  tr {x y : U A} : πpath x y → F x → GL ι ℂ

attribute [instance] Terrain.fin

namespace Terrain

variable {S : Type} [Fintype S] {A : Finset ℂ} (T : Terrain ι S A)

def localMat (x) (u : T.F x) (z : ℂ) : GL ι ℂ :=
  T.tr (direct x (toU _ z)) u

def localWrite (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).mat s (T.act (direct x (toU _ z)) u)

def localRead (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).inv (T.act (direct x (toU _ z)) u) s

structure Moderate (grade : ι → ℕ) (C H : ℝ) : Prop where
  refl (x) : T.act (.refl x) = .refl _
  trans {x y z} (p : πpath x y) (q : πpath y z) :
    T.act (p.trans q) = (T.act p).trans (T.act q)
  refl_tr (x) (u) : T.tr (.refl x) u = 1
  trans_tr {x y z} (p : πpath x y) (q : πpath y z) (u) :
    T.tr (p.trans q) u = T.tr q (T.act p u) * T.tr p u
  upper {x y} (p : πpath x y) (u) : (T.tr p u).val.BlockUnitriangular grade
  analytic_write (x u s) : AnalyticAt ℂ (T.localWrite x u s) x
  analytic_read (x u s) : AnalyticAt ℂ (T.localRead x u s) x
  analytic (x u i j) : AnalyticAt ℂ (fun z => (T.localMat x u z).val i j) (x : ℂ)
  chart_small {x r} : 1 ≤ r → InCore (exp r) x → (T.chart x).Small (H + C * r)
  tr_small {x y r} (u) : 1 ≤ r → Edge (exp r) x y →
    MatSmall (C * r) (T.tr (direct x y) u).val

variable [NeZero n] {x y : U A}

/-- Tag-to-tag transport. -/
structure Match (a : Sheet ι n → T.F x) (b : Sheet ι n → T.F y)
    (t : Transition ι) (σ : GQ) (p : πpath x y) (g : GL ι ℤ) : Prop where
  matrix (u) : T.tr p (a u) = t.dR σ g
  update (u' u) : b u' = T.act p (a u) ↔ u' = t.step σ n g * u

end Terrain

/-- Arithmetic slot data. -/
structure Slot (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  S : Type
  [fin : Fintype S]
  write : Matrix S (Sheet ι n) (PowerSeries qbar)
  read : Matrix (Sheet ι n) S (PowerSeries qbar)

attribute [instance] Slot.fin

namespace Slot
variable [NeZero n]

structure Controlled (s : Slot ι n) (t : Transition ι) (C H : ℝ) : Prop where
  card : (Fintype.card s.S : ℝ) ≤ C * Fintype.card (Sheet ι n)
  height_write (m : ℕ) : SmallHeight (H + C * m * log n) (jetMat m s.write)
  height_read (m : ℕ) : SmallHeight (H + C * m * log n) (jetMat m s.read)
  invariant (σ : GK t.K) : ∃ e : Equiv.Perm s.S,
    (∀ i u, PowerSeries.map (σ : GQ).toAlgHom.toRingHom (s.write i u) =
      s.write (e i) (t.src.orient σ n * u)) ∧
    (∀ u i, PowerSeries.map (σ : GQ).toAlgHom.toRingHom (s.read u i) =
      s.read (t.dst.orient σ n * u) (e i))

/-- Geometric provenance at a given embedding. -/
structure Scene (s : Slot ι n) (t : Transition ι) (h h' : Hol ι) (σ : GQ)
    (R δ : ℝ) (l : ℕ) (w : ℕ → qbar) (C H : ℝ) where
  A : Finset ℂ
  geom : Geometry A R
  T : Terrain ι s.S A
  moderate : T.Moderate t.grade C H
  x : U A
  y : U A
  a : Sheet ι n → T.F x
  b : Sheet ι n → T.F y
  z : ℕ → U A
  chain : Chain R δ l z
  base (i) : emb σ (w i) = z i
  path : πpath x y
  traces : Traces path l z
  target : σ = 1 → T.Match a b t σ path t.target
  moves (p : πpath x y) :
    (∀ u' u, b u' ≠ T.act p (a u)) ∨
      (∃ g ∈ t.moves σ, T.Match a b t σ p g)
  write (i u) :
    taylorSeries x (T.localWrite x (a u) i) =
      PowerSeries.map (emb σ) (s.write i u)
  read (u i) :
    taylorSeries y (T.localRead y (b u) i) =
      PowerSeries.map (emb σ) (s.read u i)
  hol (u v) :
    taylorSeries x (fun z => glEntries (T.localMat x (a u) z) v) =
      PowerSeries.map (emb σ) (glEntries h v)
  hol' (u v) :
    taylorSeries y (fun z => glEntries (T.localMat y (b u) z)⁻¹ v) =
      PowerSeries.map (emb σ) (glEntries h' v)

end Slot

def Prepared (t : Transition ι) (Q : Prop) : Prop :=
  {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite ∧
  ∃ R : ℝ, 100 ≤ R ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (l : ℕ) (w : ℕ → qbar) (C : ℕ) (h h' : Hol ι),
      (∀ i, (w i : ℂ) ∈ t.K) ∧ t.delta = w 0 - w l ∧
      1 ≤ C ∧ Light t C h ∧ Light t C h' ∧
      ∀ n : ℕ, [NeZero n] → 2 ≤ n →
        ∃ (s : Slot ι n) (H : ℝ), 1 ≤ H ∧ (Q → H ≤ (n : ℝ)^C) ∧
          s.Controlled t C H ∧
          ∀ σ, t.valid σ → Nonempty (s.Scene t h h' σ R δ l w C H)

end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_FormalHol
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal holonomy

The formal solution `H` of

`dH/dz = (∑_a e_a ω_a) H,    H(0)=1`

for given Taylor expansions `ω_a`: by repeated integration of formal series,
one word at a time. Leftmost letter is outermost integration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FormalHol
open PowerSeries

variable {K L α : Type*} [Field K] [Field L]

/-- Formal holonomy at word cutoff `n`. -/
def frame (n : ℕ) (ω : α → K⟦X⟧) : TWords K⟦X⟧ α n := Series.of (word ω)

variable (n : ℕ) (ω : α → K⟦X⟧)

lemma map_frame (φ : K →+* L) :
    Series.map (map φ) (frame n ω) = frame n (map φ ∘ ω) := by
  ext l hl
  simp [frame, Series.of_apply _ hl, map_word]

lemma frame_apply {l : List α} (h : l.length ≤ n) : frame n ω l = word ω l :=
  Series.of_apply _ h

lemma frame_nil : frame n ω [] = 1 := by
  simp [frame, word]

lemma aug_frame : Series.aug (frame n ω) = 1 := frame_nil n ω

lemma frame_cons (a) {l : List α} (h : l.length < n) :
    frame n ω (a::l) = prim (ω a * frame n ω l) := by
  rw [frame_apply _ _ h, frame_apply _ _ h.le, word]

lemma constantCoeff_frame :
    Series.map constantCoeff (frame n ω) = 1 := by
  ext l hl
  rw [Series.map_apply, Series.one_apply, frame_apply _ _ hl]
  cases l <;> simp [word, constantCoeff_prim]

variable {n}

structure Flat (H : TWords K⟦X⟧ α n) : Prop where
  deriv_nil : PowerSeries.derivative K (H []) = 0
  deriv_cons (a) (l : List α) (hl : l.length < n) :
    PowerSeries.derivative K (H (a :: l)) = ω a * H l

lemma flat_frame [CharZero K] : Flat ω (frame n ω) where
  deriv_nil := by simp [frame_nil]
  deriv_cons _ _ hl := by rw [frame_cons _ _ _ hl, derivative_prim]

variable {ω} {H H' : TWords K⟦X⟧ α n}

variable [CharZero K]

lemma Flat.unique (h : Flat ω H) (h' : Flat ω H')
    (h₀ : Series.map constantCoeff H = Series.map constantCoeff H') :
    H = H' := by
  have hc l : constantCoeff (H l) = constantCoeff (H' l) := by
    simpa using congrArg (fun f => Series.get f l) h₀
  apply Series.ext
  intro l hl
  induction l with
  | nil => exact derivative.ext (h.deriv_nil.trans h'.deriv_nil.symm) (hc _)
  | cons a l ih =>
    change l.length < n at hl
    refine derivative.ext ?_ (hc _)
    rw [h.deriv_cons _ _ hl, h'.deriv_cons _ _ hl, ih hl.le]

lemma Flat.eq_frame (h : Flat ω H)
    (h₀ : Series.map constantCoeff H = 1) : H = frame n ω :=
  h.unique (flat_frame _) (h₀.trans (constantCoeff_frame ..).symm)

end OAI.NumberTheory.Transcendence.Curves.FormalHol
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Tame
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tame functions on coverings

By `TameFn` here we mean holomorphic with moderate growth at the
punctures. We test growth along meromorphic approaches, requiring
moderate growth along arbitrary pointwise lifts (the convenient
form for taking traces). We show they give exactly elements of
finite covers over ℂ.
-/

section
noncomputable section

open Polynomial Filter Topology Bornology Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Transcendence.MumfordTate.M.RH

namespace OAI.NumberTheory.Transcendence.Curves

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable {k : Type} [Field k]

namespace Line
variable (L : Line ℂ)

abbrev Base : Set ℂ := U (L.poles (RingHom.id ℂ))

def baseEval (z : L.Base) : Sol (RingHom.id ℂ) L.R := (L.solEquiv _).symm z

@[simp] lemma baseEval_t (z : L.Base) : L.baseEval z L.t = z := L.eval_t ..

end Line

end OAI.NumberTheory.Transcendence.Curves


namespace OAI.NumberTheory.Transcendence.Curves

variable {X : Type} [TopologicalSpace X] {S : Finset ℂ}
    {p : X → U S}

namespace Cover

lemma proj_finCovering {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ) :
    FinCovering (A.proj ι) :=
  ⟨A.isCoveringMap ι, A.finite_fiber_proj ι⟩

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_RCost_Split
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A trivializing cover

For R's small-twist height estimate, we only need a weak notion of splitting:
a cover `T` together with `deg A` maps over the punctured line to `A`, bijective
on geometric fibers as a family. No geometrically connected or group condition.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace Cover

open Function

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}

/-- Pull back a point, recording that it lies in the same fiber. -/
def pullFiber (f : A →ₐ[L.R] T) {K : Type*} [CommRing K] {ι : k →+* K} {x : K}
    (p : T.Fiber ι x) : A.Fiber ι x :=
  ⟨pull f p.1, (z_pull ..).trans p.2⟩

@[simp]
theorem pullFiber_apply (f : A →ₐ[L.R] T) {K : Type*} [CommRing K]
    {ι : k →+* K} {x : K} (p : T.Fiber ι x) (a : A) :
    (pullFiber f p).1 a = p.1 (f a) := rfl

def Splits {I : Type*} (f : I → A →ₐ[L.R] T) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] {ι : k →+* K} {x : K}
    (p : T.Fiber ι x), Bijective (fun i => pullFiber (f i) p)

def SplitBy (A T : Cover L) : Prop :=
  ∃ f : Fin A.deg → A →ₐ[L.R] T, Splits f

/-- Only a weak regularity criterion. Obeys no chosen action condition. -/
def Regular (T : Cover L) : Prop := T.SplitBy T ∧ T.deg ≠ 0

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Monodromy
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.comp_map _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.ofContinuousMap_map _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monodromy on finite covers of a punctured line

We specialize covering path actions and lifting to `Cover`s, using
`Cover.Fiber` systematically. For algebraically closed base
the full faithfulness of covering monodromy extends, via
Riemann existence, to algebraic covers.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Set Function Filter Topology

variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)

abbrev projC : C(A.Pt ι, U (L.poles ι)) := ⟨_, A.continuous_proj ι⟩

def pathAction : PathAction (fun x : U (L.poles ι) => A.Fiber ι x) :=
  (Covering.action (A.isCoveringMap ι)).rename (A.projFiber ι)

def pathActionIso :
    (Covering.action (A.isCoveringMap ι)).Iso (A.pathAction ι) :=
  (Covering.action (A.isCoveringMap ι)).renameIso (A.projFiber ι)

variable {ι} {x y w : U (L.poles ι)}

/-- Monodromy. -/
def monodromy (γ : πpath x y) : A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).act γ

@[simp] theorem monodromy_trans (γ : πpath x y) (δ : πpath y w) (a : A.Fiber ι x) :
    A.monodromy (γ.trans δ) a = A.monodromy δ (A.monodromy γ a) :=
  (A.pathAction ι).act_trans γ δ a

@[simp] theorem monodromy_refl (x : U (L.poles ι)) :
    A.monodromy (.refl x) = .refl _ :=
  (A.pathAction ι).act_refl x

@[simp] theorem monodromy_symm (γ : πpath x y) :
    A.monodromy γ.symm = (A.monodromy γ).symm :=
  (A.pathAction ι).act_symm γ

theorem proj_eq (a : A.Fiber ι x) : A.proj ι a.val = x :=
  Subtype.ext a.property

theorem monodromy_eq_iff (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y) :
    A.monodromy γ a = b ↔ ∃ Γ : πpath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b) := by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  exact Covering.monodromy_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)

def lift (γ : πpath x y) (a : A.Fiber ι x) :
    πpath a.val (A.monodromy γ a).val :=
  (A.isCoveringMap ι).liftPathQuotient γ ((A.projFiber ι x).symm a)

theorem proj_map_injective {a b : A.Pt ι} :
    Injective ((·.map (A.projC ι)) : πpath a b → _) :=
  (A.isCoveringMap ι).injective_path_homotopic_map _ _

theorem proj_lift (γ : πpath x y) (a : A.Fiber ι x) :
    (A.lift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.monodromy γ a)) :=
  (A.isCoveringMap ι).map_liftPathQuotient γ ((A.projFiber ι x).symm a)

theorem monodromy_eq (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : πpath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.monodromy γ a = b :=
  (A.monodromy_eq_iff γ a b).mpr ⟨Γ,h⟩

theorem lift_unique (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : πpath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.lift γ a = Γ.cast rfl (congrArg _ (A.monodromy_eq γ a b Γ h)) := by
  apply A.proj_map_injective
  beta_reduce
  rw [proj_lift, Path.Homotopic.Quotient.map_cast, h, Path.Homotopic.Quotient.cast_cast]

theorem lift_trans (γ : πpath x y) (δ : πpath y w) (a : A.Fiber ι x) :
    A.lift (γ.trans δ) a =
      ((A.lift γ a).trans (A.lift δ (A.monodromy γ a))).cast rfl
        (congrArg _ (A.monodromy_trans γ δ a)) := by
  refine A.lift_unique _ a _ _ ?_
  rw [πpath.map_trans, proj_lift, proj_lift, ← πpath.cast_trans]

theorem lift_refl (x : U (L.poles ι)) (a : A.Fiber ι x) :
    A.lift (.refl x) a = (Path.Homotopic.Quotient.refl a.val).cast rfl (by simp) := by
  refine A.lift_unique _ a a _ ?_
  have e {x y : U (L.poles ι)} (h : y = x) :
      (Path.Homotopic.Quotient.refl x).cast h h = .refl y := by subst x; simp
  rw [e]; simp

/-! ## Profinite version -/

def proMonodromy (γ : ProPath x y) : A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).proAct γ

@[simp] theorem proMonodromy_trans (γ : ProPath x y) (δ : ProPath y w) (a : A.Fiber ι x) :
    A.proMonodromy (γ.trans δ) a = A.proMonodromy δ (A.proMonodromy γ a) :=
  (A.pathAction ι).proAct_trans γ δ a

@[simp] theorem proMonodromy_refl (x : U (L.poles ι)) :
    A.proMonodromy (.refl x) = .refl _ :=
  (A.pathAction ι).proAct_refl

@[simp] theorem proMonodromy_symm (γ : ProPath x y) :
    A.proMonodromy γ.symm = (A.proMonodromy γ).symm :=
  (A.pathAction ι).proAct_symm γ


theorem proMonodromy_eq_iff (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y) :
    A.proMonodromy γ a = b ↔ ∃ Γ : ProPath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b) := by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  have : Finite (Pfiber (A.proj ι) x) := (A.proj_finCovering ι).finite x
  change ((A.pathActionIso ι).symm.e y) ((A.pathAction ι).proAct _ _) = _ ↔ _
  rw [← (A.pathActionIso ι).symm.proAct]
  exact Covering.proAct_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)

def proLift (γ : ProPath x y) (a : A.Fiber ι x) :
    ProPath a.val (A.proMonodromy γ a).val :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose

theorem proj_proMap_injective {a b : A.Pt ι} :
    Injective ((·.map (A.projC ι)) : ProPath a b → _) :=
  have : Finite (Pfiber (A.proj ι) (A.proj ι a)) := (A.proj_finCovering ι).finite _
  Covering.proMap_injective (A.isCoveringMap ι) _ _

theorem proj_proLift (γ : ProPath x y) (a : A.Fiber ι x) :
    (A.proLift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.proMonodromy γ a)) :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose_spec

theorem proMonodromy_eq (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : ProPath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proMonodromy γ a = b :=
  (A.proMonodromy_eq_iff γ a b).mpr ⟨Γ,h⟩

theorem proLift_unique (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : ProPath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proLift γ a = Γ.cast rfl (congrArg _ (A.proMonodromy_eq γ a b Γ h)) := by
  apply A.proj_proMap_injective
  beta_reduce
  rw [proj_proLift, ProPath.map_cast, h, ProPath.cast_cast]

@[simp] theorem proMonodromy_of (γ : πpath x y) :
    A.proMonodromy (.of γ) = A.monodromy γ :=
  (A.pathAction ι).proAct_of γ

theorem proLift_of (γ : πpath x y) (a : A.Fiber ι x) :
    A.proLift (.of γ) a = (ProPath.of (A.lift γ a)).cast rfl (by simp) := by
  refine A.proLift_unique _ a _ _ ?_
  rw [ProPath.map_of, proj_lift, ProPath.of_cast]

/-! ## Naturality -/

variable {A} {B : Cover L}

abbrev pullC (f : A →ₐ[L.R] B) (ι : k →+* ℂ) :
    C(B.Pt ι, A.Pt ι) := ⟨_,continuous_pull f ι⟩

theorem monodromy_pull (f : A →ₐ[L.R] B) (γ : πpath x y) (a : B.Fiber ι x) :
    A.monodromy γ (pullFiber f a) = pullFiber f (B.monodromy γ a) := by
  apply A.monodromy_eq γ _ _ ((B.lift γ a).map (pullC f ι))
  erw [← Path.Homotopic.Quotient.map_comp,
    πpath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f), proj_lift,
    Path.Homotopic.Quotient.cast_cast]
  rfl

theorem proMonodromy_pull (f : A →ₐ[L.R] B) (γ : ProPath x y) (a : B.Fiber ι x) :
    A.proMonodromy γ (pullFiber f a) = pullFiber f (B.proMonodromy γ a) := by
  apply A.proMonodromy_eq γ _ _ ((B.proLift γ a).map (pullC f ι))
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f),
    proj_proLift, ProPath.cast_cast]
  rfl

theorem proLift_pull (f : A →ₐ[L.R] B) (γ : ProPath x y) (a : B.Fiber ι x) :
    A.proLift γ (pullFiber f a) =
      ((B.proLift γ a).map (pullC f ι)).cast rfl
        (congrArg Subtype.val (proMonodromy_pull f γ a)) := by
  refine A.proLift_unique γ (pullFiber f a) (pullFiber f _) _ ?_
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f),
    proj_proLift, ProPath.cast_cast]
  rfl

/-! ## Full faithfulness -/

variable (x)

variable {x} (A)

theorem locallyPath (ι : k →+* ℂ) :
    LocallyPathConnectedSpace (A.Pt ι) :=
  Covering.locallyPath (A.isCoveringMap ι)

/-! ## Local sections -/

def directSection (x : U (L.poles ι)) (a : A.Fiber ι x) (t : ℂ) : A.Pt ι :=
  (A.monodromy (direct x (toU _ t)) a).val

theorem tendsto_monodromy (a : A.Fiber ι x) :
    Tendsto (fun y => (A.monodromy (direct x y) a).val) (𝓝 x) (𝓝 a.val) :=
  (A.isCoveringMap ι).tendsto_monodromy_direct ((A.projFiber ι x).symm a)

theorem continuousAt_monodromy (a : A.Fiber ι x)
    (h : segment ℝ (x : ℂ) y ⊆ U (L.poles ι)) :
    ContinuousAt (fun y => (A.monodromy (direct x y) a).val) y := by
  apply (A.tendsto_monodromy (A.monodromy (direct x y) a)).congr'
  filter_upwards [eventually_direct_trans h] with _ he
  rw [← he, monodromy_trans]

@[simp] theorem directSection_coe (a : A.Fiber ι x) (y : U (L.poles ι)) :
    A.directSection x a y = (A.monodromy (direct x y) a).val := by
  rw [directSection, toU_coe]

theorem z_directSection (a : A.Fiber ι x) {t : ℂ} (ht : t ∈ U (L.poles ι)) :
    A.z (A.directSection x a t) = t :=
  (A.monodromy _ a).prop.trans (coe_toU ht)

theorem continuousAt_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    ContinuousAt (A.directSection x a) t := by
  let y : U (L.poles ι) := ⟨t,h (right_mem_segment ..)⟩
  change Tendsto _ (𝓝 t) (𝓝 (A.directSection x a y))
  rw [directSection_coe]
  exact (A.continuousAt_monodromy (y := y) a h).tendsto.comp (tendsto_toU y)

open Analytic

theorem holAt_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    HolAt (A.directSection x a) t :=
  (A.regAt_z_iff (A.continuousAt_directSection a h)).mp <|
    holAt_iff.mpr (analyticAt_id.congr
      (((isOpen_U _).eventually_mem (h (right_mem_segment ..))).mono
        (fun _ hw => (A.z_directSection a hw).symm)))

theorem analytic_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) (s : A) :
    AnalyticAt ℂ (fun w => A.directSection x a w s) t :=
  ((Sol.regAt_apply _ s).comp (A.holAt_directSection a h)).analyticAt

theorem proj_lift_direct (a : A.Fiber ι x) (y : U (L.poles ι)) :
    (A.lift (direct x y) a).map (A.projC ι) = direct _ _ := by
  rw [proj_lift, direct_cast]
  rfl

theorem extend_lift_direct {s : Set ℂ} (cs : Convex ℝ s) (hs : s ⊆ U (L.poles ι))
    (hx : (x : ℂ) ∈ s) (a : A.Fiber ι x)
    (r : Path (A.monodromy (direct x y) a).val (A.monodromy (direct x w) a).val)
    (hr : ∀ u, A.z (r u) ∈ s) :
    A.lift (direct x w) a = (A.lift (direct x y) a).trans (.mk r) := by
  apply A.proj_map_injective
  beta_reduce
  have e : (Path.Homotopic.Quotient.mk r).map (A.projC ι) = direct _ _ :=
    eq_direct (p := r.map (A.projC ι).continuous) cs hs hr
  rw [πpath.map_trans, e, proj_lift_direct, proj_lift_direct]
  apply (direct_trans cs hs _ _ _).symm
  · change A.z a.val ∈ s; rw [a.property]; exact hx
  · simpa using hr 0
  · simpa using hr 1

/-- In the format of `BranchAt` from `Curves.Integrals.PathDeriv`. -/
theorem branch_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    ∀ V ∈ 𝓝 (A.directSection x a t), ∀ᶠ w in 𝓝 t,
      ∃ r : Path (A.directSection x a t) (A.directSection x a w),
        (∀ u, r u ∈ V) ∧
          A.lift (direct x (toU _ w)) a =
            (A.lift (direct x (toU _ t)) a).trans (.mk r) := by
  intro V hV
  have := A.locallyPath ι
  obtain ⟨s,hs,os,cs,hx,ht⟩ :=
    exists_open_convex_of_segment_subset (isOpen_U _) h
  have hn : A.z ⁻¹' s ∈ 𝓝 (A.directSection x a t) := by
    apply (os.preimage (A.continuous_z ι)).mem_nhds
    show A.z _ ∈ s
    rw [z_directSection A a (hs ht)]
    exact ht
  filter_upwards [(A.continuousAt_directSection a h).tendsto.eventually
    (pathComponentIn_mem_nhds (inter_mem hV hn))] with _ hj
  obtain ⟨r,hr⟩ := hj
  exact ⟨r, fun u => (hr u).1, A.extend_lift_direct cs hs hx a r (fun u => (hr u).2)⟩

/-! ## The unit cover -/

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary Taylor series on étale covers of punctured lines

* `A.taylor p : A.Pt ...` is the ring hom giving the series at a point
  (with respect to the pulled-back coordinate, parameter positive).
* `A.jets a l` gives jets on all sheets at `a`, truncation length `l`.
* `A.hasse n` is the corresponding Hasse derivative on `A`.
* `A.δ` is derivative w.r.t. the coordinate.
* `A.ω` identifies `A` with its Kähler differentials over the base field.

No characteristic assumption needed here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open scoped Polynomial
open PowerSeries

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {M : Type*} [CommRing M] {ι : k →+* M}

theorem etale_poly : Algebra.Etale k[X] A := by
  have := Algebra.Etale.of_isLocalizationAway (A := L.R) L.d
  exact Algebra.Etale.comp _ L.R _

attribute [local instance] etale_poly

section Taylor
variable (p : A.Pt ι)

theorem taylor_exists :
    ∃ g : A.Pt (C.comp ι),
      (∀ f : k[X], g (algebraMap _ _ f) =
        (Polynomial.taylor (A.z p) (f.map ι) : M⟦X⟧)) ∧
      ∀ x, constantCoeff (g x) = p x := by
  let base := Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom (A.z p)).toRingHom.comp (Polynomial.mapRingHom ι))
  have hb (f : k[X]) : base f = Polynomial.taylor (A.z p) (f.map ι) := rfl
  have hc (f : k[X]) : constantCoeff (base f) = p.toRingHom (algebraMap _ _ f) := by
    rw [hb, ← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
        Polynomial.taylor_coeff_zero, Polynomial.eval_map,
        IsScalarTower.algebraMap_apply _ L.R]
    exact (L.sol_poly (A.res p) f).symm
  obtain ⟨g, hg, hg0⟩ := Taylor.exists_lift _ _ hc
  have hm (c : k) : g (algebraMap k A c) = (C.comp ι) c := by
    rw [IsScalarTower.algebraMap_apply k k[X], hg, hb]
    simp
  exact ⟨⟨g, hm⟩, hg, hg0⟩

/-- Formal Taylor expansion at a point. -/
def taylor : A.Pt (C.comp ι) := (taylor_exists A p).choose

theorem taylor_poly (f : k[X]) :
    A.taylor p (algebraMap _ _ f) = Polynomial.taylor (A.z p) (f.map ι) :=
  (taylor_exists A p).choose_spec.1 f

@[simp] theorem constantCoeff_taylor (x : A) :
    constantCoeff (A.taylor p x) = p x :=
  (taylor_exists A p).choose_spec.2 x

theorem coeff_zero_taylor (x : A) :
    coeff 0 (A.taylor p x) = p x := by simp

@[simp] theorem taylor_t : A.taylor p A.t = C (A.z p) + X := by
  rw [A.t_eq, taylor_poly, add_comm]
  simp

theorem taylor_algebraMap (c : k) :
    A.taylor p (algebraMap k A c) = C (ι c) :=
  Sol.commutes _ _

theorem taylor_smul (c : k) (x : A) :
    A.taylor p (c • x) = ι c • A.taylor p x := by
  rw [Algebra.smul_def, map_mul, taylor_algebraMap, smul_eq_C_mul]

/-- Characterization by base, coordinate and constants. -/
theorem taylor_eq (f : A →+* M⟦X⟧)
    (hk : ∀ c : k, f (algebraMap k A c) = C (ι c))
    (ht : f A.t = C (A.z p) + X)
    (h0 : ∀ x, constantCoeff (f x) = p x)
    (x : A) : A.taylor p x = f x := by
  suffices (A.taylor p).toRingHom = f from DFunLike.congr_fun this x
  apply Taylor.ext k[X] _ (fun x => (constantCoeff_taylor ..).trans (h0 x).symm)
  suffices (A.taylor p).toRingHom.comp (algebraMap k[X] A) =
      f.comp (algebraMap k[X] A) from DFunLike.congr_fun this
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, hk]
    exact taylor_algebraMap ..
  · simp only [RingHom.comp_apply, ← t_eq, ht, Sol.coe_toRingHom, taylor_t]

@[simp] theorem taylor_map {N : Type*} [CommRing N] (σ : M →+* N) (x : A) :
    A.taylor (p.map σ) x = _root_.PowerSeries.map σ (A.taylor p x) := by
  apply taylor_eq _ _ ((_root_.PowerSeries.map σ).comp (A.taylor p).toRingHom) _ _ _ x <;>
    simp [z]
  intro y
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_taylor]

@[simp] theorem taylor_ofEq {ι' : k →+* M} (e : ι = ι') (x : A) :
    A.taylor (p.ofEq e) x = A.taylor p x := by
  subst e; rfl

variable {A}

@[simp] theorem taylor_pull {B : Cover L} (f : A →ₐ[L.R] B) (q : B.Pt ι) (x : A) :
    A.taylor (pull f q) x = B.taylor q (f x) := by
  apply taylor_eq _ _ ((B.taylor q).toRingHom.comp f.toRingHom) _ _ _ x
  · intro c
    rw [RingHom.comp_apply,
        show f.toRingHom (algebraMap _ _ c) = _ from (f.restrictScalars k).commutes c]
    exact taylor_algebraMap ..
  · rw [RingHom.comp_apply,
        show f.toRingHom A.t = B.t from f.commutes _, z_pull]
    exact taylor_t ..
  · simp

end Taylor

section Hasse

/-- Universal Taylor series (positive formal translation). -/
def τ : A.Pt (C.comp (algebraMap k A)) :=
  A.taylor ⟨RingHom.id A, fun _ => rfl⟩

@[simp] theorem τ_t : A.τ A.t = C A.t + X := taylor_t _ _

theorem τ_poly (f : k[X]) :
    A.τ (algebraMap _ _ f) = Polynomial.taylor A.t (f.map (algebraMap _ _)) :=
  taylor_poly _ _ _

@[simp] theorem constantCoeff_τ (x : A) : constantCoeff (A.τ x) = x :=
  constantCoeff_taylor _ _ _

theorem taylor_eq_map_τ (p : A.Pt ι) (x : A) :
    A.taylor p x = _root_.PowerSeries.map p.toRingHom (A.τ x) := by
  let gen : A.Pt (algebraMap k A) := ⟨RingHom.id _, fun _ => rfl⟩
  have e : p.toRingHom.comp (algebraMap k A) = ι := RingHom.ext p.commutes
  calc
    _ = A.taylor ((gen.map p.toRingHom).ofEq e) x := rfl
    _ = _ := (taylor_ofEq ..).trans (taylor_map ..)

/-- Hasse derivative (series coefficient). -/
def hasse (n : ℕ) : A →ₗ[k] A where
  toFun x := coeff n (A.τ x)
  map_add' _ _ := by simp
  map_smul' c x := by
    simp [Algebra.smul_def]

theorem coeff_τ (n : ℕ) (x : A) : coeff n (A.τ x) = A.hasse n x := by rfl

theorem coeff_taylor (n : ℕ) (p : A.Pt ι) (x : A) :
    coeff n (A.taylor p x) = p (A.hasse n x) := by
  rw [taylor_eq_map_τ, coeff_map]; rfl

@[simp] theorem hasse_zero (x : A) : A.hasse 0 x = x := by
  rw [← coeff_τ, coeff_zero_eq_constantCoeff, constantCoeff_τ]

theorem aeval_t (f : k[X]) : Polynomial.aeval A.t f = algebraMap _ _ f := by
  have : Polynomial.aeval A.t = IsScalarTower.toAlgHom k k[X] A :=
    Polynomial.algHom_ext (by simp [A.t_eq])
  rw [this]; rfl

theorem hasse_poly (n : ℕ) (f : k[X]) :
    A.hasse n (algebraMap _ _ f) = algebraMap _ _ (Polynomial.hasseDeriv n f) := by
  have e : Polynomial.hasseDeriv n (f.map (algebraMap k A)) =
      (Polynomial.hasseDeriv n f).map (algebraMap k A) := by
    ext i
    simp [Polynomial.hasseDeriv_coeff]
  rw [← coeff_τ, τ_poly, Polynomial.coeff_coe, Polynomial.taylor_coeff, e,
      Polynomial.eval_map, ← Polynomial.aeval_def, aeval_t]

end Hasse

section Derivation

/-- Derivative w.r.t. the coordinate. -/
def δ : Derivation k A A :=
  Derivation.mk' (A.hasse 1) fun x y => by
    rw [← coeff_τ, map_mul, coeff_one_mul, constantCoeff_τ, constantCoeff_τ,
        coeff_τ, coeff_τ, smul_eq_mul, smul_eq_mul, add_comm]
    exact congrArg₂ _ (mul_comm ..) (mul_comm ..)

theorem hasse_one (x : A) : A.hasse 1 x = A.δ x := by rfl

theorem δ_poly (f : k[X]) :
    A.δ (algebraMap _ _ f) = algebraMap _ _ (Polynomial.derivative f) := by
  rw [← hasse_one, hasse_poly, Polynomial.hasseDeriv_one]

@[simp] theorem δ_t : A.δ A.t = 1 := by
  rw [A.t_eq, δ_poly, Polynomial.derivative_X, map_one]

open KaehlerDifferential

variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

omit [IsScalarTower k A N] in
theorem derivation_zero (d : Derivation k A N) (ht : d A.t = 0)
    (x : A) : d x = 0 := by
  -- Vanishing on polynomials; use relative unramifiedness.
  let := Module.compHom N (algebraMap k[X] A)
  let : IsScalarTower k[X] A N := .of_algebraMap_smul fun _ _ => rfl
  let d' : Derivation k[X] A N := {
    toFun := d
    map_add' := map_add d
    map_smul' := by
      intro f a
      have : d (algebraMap k[X] A f) = 0 := by
        rw [← aeval_t, Derivation.map_aeval, ht, smul_zero]
      rw [Algebra.smul_def, d.leibniz, this, smul_zero, add_zero]
      rfl
    leibniz' := d.leibniz
    map_one_eq_zero' := d.map_one_eq_zero }
  change d' x = 0
  rw [← Derivation.liftKaehlerDifferential_comp_D]
  rw [Subsingleton.elim (D _ _ x) 0, map_zero]

theorem derivation_apply (d : Derivation k A N) (x : A) :
    d x = A.δ x • d A.t := by
  let d' := (LinearMap.toSpanSingleton A N (d A.t)).compDer A.δ
  have ht : (d - d') A.t = 0 := by
    change d A.t - A.δ A.t • d A.t = 0
    rw [δ_t, one_smul, sub_self]
  exact sub_eq_zero.mp (derivation_zero A _ ht x)

/-- Identification with Kähler differentials, sending `a` to `a dt`. -/
def ω : A ≃ₗ[A] Ω[A⁄k] := by
  refine LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton A _ (D k A A.t))
    A.δ.liftKaehlerDifferential ?_ ?_
  · ext x
    change A.δ.liftKaehlerDifferential (D k A x) • D k A A.t = _
    rw [Derivation.liftKaehlerDifferential_comp_D]
    exact (derivation_apply A (D k A) x).symm
  · apply LinearMap.ext
    intro x
    change A.δ.liftKaehlerDifferential (x • D k A A.t) = x
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, δ_t, smul_eq_mul, mul_one]

theorem ω_apply (x : A) : A.ω x = x • D k A A.t := by rfl

@[simp] theorem ω_δ (x : A) : A.ω (A.δ x) = D k A x := by
  rw [ω_apply]; exact (derivation_apply ..).symm

@[simp] theorem ω_symm_D (x : A) : A.ω.symm (D k A x) = A.δ x := by
  rw [← ω_δ, LinearEquiv.symm_apply_apply]

end Derivation

section Jets
variable (a : k) (l : ℕ)

/-- Window of ordinary jets, truncation length `l`. -/
@[expose] def jets : A →ₗ[k] (A.Fiber (.id k) a × Fin l → k) where
  toFun x i := coeff (i.2 : ℕ) (A.taylor i.1.1 x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [taylor_smul]

end Jets

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Analytic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Analytic realization of ordinary Taylor series on covers

An analytic branch recovers exactly the formal Taylor series of each function
on a cover, by infinitesimal uniqueness. Thus also the derivative etc.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Filter PowerSeries
open scoped Topology

variable {k : Type} [Field k] {L : Line k} (A : Cover L) {ι : k →+* ℂ}
variable {z₀ : ℂ} {p : ℂ → A.Pt ι}
    (hz : ∀ᶠ z in 𝓝 z₀, A.z (p z) = z)
    (h : ∀ a, AnalyticAt ℂ (fun z => p z a) z₀)
include hz h

theorem taylorSeries_eq_taylor (a : A) :
    taylorSeries z₀ (fun z => p z a) = A.taylor (p z₀) a := by
  let T : A →+* PowerSeries ℂ := {
    toFun a := taylorSeries z₀ fun z => p z a
    map_zero' := by simp
    map_one' := by simp
    map_add' := by
      intro a b
      simp only [map_add]
      exact taylorSeries_fun_add (h a) (h b)
    map_mul' := by
      intro a b
      simp only [map_mul]
      exact taylorSeries_fun_mul (h a) (h b) }
  refine (A.taylor_eq (p z₀) T ?_ ?_ ?_ a).symm
  · simp [T]
  · rw [hz.self_of_nhds, add_comm, ← taylorSeries_id]
    exact taylorSeries_congr hz
  · exact fun _ => constantCoeff_taylorSeries ..

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_FormalHeight
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear height growth for formal series & holonomies

`LinearJetHeight` means the joint affine height of coefficients through degree n
is O(n+1). The condition is preserved by arithmetic, and also by integration
(lcm estimate). We apply it to formal holonomy series, both directions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open PowerSeries Real Emb

variable {K : Type*} [Field K] [CharZero K]

/-- Linear joint height growth (we'll use this over algebraic extensions of ℚ). -/
def LinearJetHeight (f : K⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, affineHeight (fun i : Fin (n+1) => coeff i f) ≤ C * (n+1)

namespace LinearJetHeight

variable {f g : K⟦X⟧}

variable [Algebra.IsAlgebraic ℚ K]

lemma add (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f + g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+a+b, by positivity, fun n => ?_⟩
  simp_rw [map_add]
  refine (affineHeight_add_le (Set.finite_range _) (Set.finite_range _)).trans ?_
  linarith [hf n, hg n, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma mul (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f * g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+(a+b), by positivity, fun n => ?_⟩
  have ba := (budget_logsAff (Set.finite_range _)).mono (hf n)
  have bb := (budget_logsAff (Set.finite_range _)).mono (hg n)
  rw [add_mul, add_mul, one_mul]
  refine ((budget_arch (by positivity)).add (ba.add bb)).aff ?_
  intro v i
  rw [coeff_mul]
  apply v.abv_sum_le_of_card
  · refine le_trans ?_ (add_one_le_exp _)
    rw [Finset.Nat.card_antidiagonal]
    exact_mod_cast (by omega : i.val + 1 ≤ n + 1 + 1)
  intro u hu
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
  rw [map_mul, exp_add]
  refine mul_le_mul ?_ ?_ (v.abv.nonneg _) (exp_nonneg _)
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i f)) ⟨u.1,by omega⟩
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i g)) ⟨u.2,by omega⟩

lemma of_finite_range (h : (Set.range (fun i => coeff i f)).Finite) : LinearJetHeight f :=
  ⟨_, affineHeight_nonneg (fun i => coeff i f), fun n =>
    (affineHeight_comp_le h Fin.val).trans (le_mul_of_one_le_right
      (affineHeight_nonneg _) (by simp))⟩

lemma const (x : K) : LinearJetHeight (C x) := by
  refine of_finite_range (((Set.finite_singleton x).insert (0 : K)).subset ?_)
  rintro _ ⟨i,rfl⟩; by_cases h : i = 0 <;> simp [coeff_C,h]

end LinearJetHeight

variable [Algebra.IsAlgebraic ℚ K]

/-- Series of linear height growth. -/
def linearJetAlgebra (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    Subalgebra K K⟦X⟧ where
  carrier := {f | LinearJetHeight f}
  add_mem' := LinearJetHeight.add
  mul_mem' := LinearJetHeight.mul
  algebraMap_mem' x := by rw [PowerSeries.algebraMap_apply]; exact LinearJetHeight.const _

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_FrameDefs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sections on a finite cover

`A.reg` is the normalization over the affine line, `A.W n` the corresponding
global sections with pole bound n at infinity (using power-series points).
A frame is an `L.R`-basis giving a splitting: sections are uniquely polynomial
combinations with known degree bounds.
We use these notions in characteristic zero, so that tame Puiseux expansions suffice.
`Frame.regBasis` is the corresponding basis over the polynomial ring and
`Frame.WBasis` a monomial basis of `A.W n`. Their coordinates extract from
`Frame.coordPoly`. Existence of frames will be proved separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module
variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

abbrev emb : k[X] →ₐ[k] L.R := IsScalarTower.toAlgHom _ _ _

/-- Polynomials of bounded degree (allowing negative bounds). -/
def Bdd (n : ℤ) : Submodule k L.R :=
  (degreeLT k (n+1).toNat).map L.emb.toLinearMap

theorem mem_Bdd {n : ℤ} {a : L.R} :
    a ∈ L.Bdd n ↔
      ∃ p : k[X], (p ≠ 0 → (p.natDegree : ℤ) ≤ n) ∧ algebraMap k[X] L.R p = a := by
  apply exists_congr
  intro p
  apply and_congr_left'
  by_cases hp : p = 0
  · simp [hp]
  rw [SetLike.mem_coe, mem_degreeLT, degree_eq_natDegree hp, Nat.cast_lt, imp_iff_right hp]
  omega

@[simp] theorem algebraMap_mem_Bdd {n : ℤ} {p : k[X]} :
    algebraMap k[X] L.R p ∈ L.Bdd n ↔ (p ≠ 0 → (p.natDegree : ℤ) ≤ n) := by
  simp [L.mem_Bdd, L.injective.eq_iff]

theorem exists_poly :
    ∃ g, g ∘ₗ L.emb.toLinearMap = LinearMap.id :=
  L.emb.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr L.injective)

/-- Extract the polynomial (arbitrary linear extension elsewhere). -/
def poly : L.R →ₗ[k] k[X] := L.exists_poly.choose

@[simp] theorem poly_algebraMap (p : k[X]) :
    L.poly (algebraMap k[X] L.R p) = p :=
  DFunLike.congr_fun L.exists_poly.choose_spec p

end Line

namespace Cover

variable {L : Line k} (A : Cover L)

def reg : Subalgebra k[X] A := integralClosure k[X] A

open HahnSeries
open scoped LaurentSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra

/-- Sections of the normalization with pole bound n at infinity.
For negative n, this means a required zero at infinity.
We test after ramifying (the order bound is multiplied by e upstairs). -/
def W (n : ℤ) : Submodule k A where
  carrier := {a | a ∈ A.reg ∧ ∀ (K : Type) [Field K] (ι : k →+* K) (e : ℕ+)
    (p : A.Pt ((HahnSeries.C : K →+* K⸨X⸩).comp ι)),
    A.z p = single (-(e : ℤ)) 1 → ((-n * e : ℤ) : WithTop ℤ) ≤ (p a).orderTop}
  zero_mem' := ⟨A.reg.zero_mem, by intros; rw [map_zero, orderTop_zero]; exact le_top⟩
  add_mem' := fun ha hb => ⟨A.reg.add_mem ha.1 hb.1, fun K _ ι e p hp => by
    rw [map_add]
    exact le_trans (le_min (ha.2 K ι e p hp) (hb.2 K ι e p hp)) min_orderTop_le_orderTop_add⟩
  smul_mem' := fun c _ ha =>
    ⟨(A.reg.restrictScalars k).smul_mem ha.1 c, fun K _ ι e p hp => by
      rw [Sol.map_smul, orderTop_mul]
      exact (ha.2 K ι e p hp).trans (le_add_of_nonneg_left orderTop_single_le)⟩

variable {A} {m n : ℤ} {a b : A}

variable (A)

variable {A}

variable (A)

/-- A basis splitting the normalization. -/
structure Frame (ι : Type) extends Basis ι L.R A where
  wt : ι → ℕ
  mem_reg_iff {a : A} :
    a ∈ A.reg ↔ ∀ i, ∃ p : k[X], algebraMap k[X] L.R p = toBasis.repr a i
  mem_W_iff {a : A} {n : ℤ} :
    a ∈ A.W n ↔ ∀ i, toBasis.repr a i ∈ L.Bdd (n - wt i)

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

instance instCoeFunForallCarrier : CoeFun (A.Frame ι) (fun _ => ι → A) := ⟨fun F => F.toBasis⟩

@[simp] theorem coe_toBasis : ⇑F.toBasis = F := rfl

@[simp] theorem repr_self (i : ι) : F.repr (F i) = Finsupp.single i 1 := F.toBasis.repr_self _

variable (n)

variable {κ : Type}

def reindex (e : ι ≃ κ) : A.Frame κ where
  toBasis := F.toBasis.reindex e
  wt i := F.wt (e.symm i)
  mem_reg_iff := by
    intro a
    rw [F.mem_reg_iff, ← e.forall_congr_right]
    simp
  mem_W_iff := by
    intro a n
    rw [F.mem_W_iff, ← e.forall_congr_right]
    simp

@[simp] theorem reindex_toBasis (e : ι ≃ κ) :
    (F.reindex e).toBasis = F.toBasis.reindex e := rfl

@[simp] theorem reindex_apply (e : ι ≃ κ) (j : κ) : F.reindex e j = F (e.symm j) :=
  F.toBasis.reindex_apply e j

@[simp] theorem reindex_wt (e : ι ≃ κ) (j : κ) :
    (F.reindex e).wt j = F.wt (e.symm j) := rfl

end Frame
end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Branch
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal branches near a point (or infinity) on a finite cover

* `Line.coord x e` is $x+X^e$ for a finite center, $X^{-e}$ for infinity.
* `L.subst ι x e` evaluates the line at that coordinate, giving Laurent series.
* `A.Branch ι x e` is a point on the finite cover above that coordinate;
  evaluate as `p.val a`.
* `A.Unwinds ι x e` says we have as many such points as possible.
  `A.exists_unwinds ι x` over an algebraically closed field in characteristic 0,
  for some positive ramification index, follows from Puiseux.

This file also computes coefficients and orders of polynomials under substitution.
We then combine local tests for elements of A:
* `reg_of_branch` and `Branch.hasOrder_some`: regularity (integrality over the
  polynomial ring) iff all branches over finite points are bounded. It is enough to check
  unwinding branches over the zeros of d.
* `mem_W_iff_charpoly`: the pole-order filtration is exactly characterized by
  degree bounds for characteristic polynomial coefficients.
  `A.chi a i` is the i-th coefficient as a polynomial (for regular a).
* `Unwinds.initial`: when all branches above a fixed point have order ≥n, their
  n-th coefficients are roots of a monic polynomial with coefficients read from
  the characteristic polynomial.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open LaurentSeries HahnSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra
open Polynomial hiding C expand

variable {k K F : Type} [Field k] [Field K] [Field F]

namespace Line

variable (x : Option K) (e : ℕ+)

theorem expand_coord (d : ℕ+) :
    expand d (coord x e) = coord x (d*e) := by
  cases x <;> simp

theorem mapHom_coord (f : K →+* F) :
    mapHom f (coord x e) = coord (x.map f) e := by
  cases x <;> simp

theorem rescale_coord (u : Kˣ) (hu : u ^ (e : ℕ) = 1) :
    rescale u (coord x e) = coord x e := by
  cases x <;> simp [hu]

end Line

namespace Line
variable (L : Line k) (ι : k →+* K) (x : Option K) (e : ℕ+)

def subst : Sol ((C : K →+* K⸨X⸩).comp ι) L.R :=
  L.eval _ _ (eval₂_coord_ne x e ι L.ne).isUnit

@[simp] theorem subst_t : L.subst ι x e L.t = coord x e := L.eval_t ..

end Line

namespace Cover

variable {L : Line k} (A : Cover L)
  (ι : k →+* K) (x : Option K) (e : ℕ+)

/-- Coefficient, indexed from the top, of a regular element's characteristic polynomial.
Arbitrary polynomial projection for nonregular elements. Use with `i ≤ A.deg`. -/
def chi (a : A) (i : ℕ) : k[X] :=
  L.poly ((A.charpoly a).coeff (A.deg - i))

/-- Evaluate as `p.val a`. -/
abbrev Branch :=
  A.Fiber (C.comp ι) (Line.coord x e)

variable {A ι x e}

namespace Branch

variable (p : A.Branch ι x e)

theorem t : p.val A.t = Line.coord x e := p.property

/-- Coefficient extension. -/
def map (f : K →+* F) : A.Branch (f.comp ι) (x.map f) e :=
  ⟨⟨(mapHom f).comp p.val.toRingHom, by simp⟩,
    show mapHom f (p.val A.t) = _ by rw [p.t, Line.mapHom_coord]⟩

@[simp] theorem map_apply (f : K →+* F) (a : A) :
    (p.map f).val a = mapHom f (p.val a) := rfl

/-- Further ramify. -/
def expand (d : ℕ+) : A.Branch ι x (d*e) :=
  ⟨⟨(LaurentSeries.expand d).toRingHom.comp p.val.toRingHom, by simp⟩,
    show LaurentSeries.expand d (p.val A.t) = _ by rw [p.t, Line.expand_coord]⟩
@[simp] theorem expand_apply (d : ℕ+) (a : A) :
    (p.expand d).val a = LaurentSeries.expand d (p.val a) := rfl

/-- Rescale by a root of unity. -/
def rescale (u : Kˣ) (hu : u ^ (e : ℕ) = 1) : A.Branch ι x e :=
  ⟨⟨(LaurentSeries.rescale u).toRingHom.comp p.val.toRingHom, by simp⟩,
    show LaurentSeries.rescale u (p.val A.t) = _ by rw [p.t, Line.rescale_coord _ _ u hu]⟩

@[simp] theorem rescale_apply (u : Kˣ) (hu) (a : A) :
    (p.rescale u hu).val a = LaurentSeries.rescale u (p.val a) := rfl

end Branch

namespace Change
variable {M : Line F} {B : Cover M}
  {σ : k →+* F} (u : Change σ A B)
  (τ : F →+* K)

def branch (x : Option K) (e : ℕ+) :
    B.Branch τ x e ≃ A.Branch (τ.comp σ) x e :=
  u.fiber (C.comp τ) (Line.coord x e)

@[simp] theorem branch_apply (p : B.Branch τ x e) (a : A) :
    (u.branch τ x e p).val a = p.val (u a) := rfl

@[simp] theorem branch_symm_apply (p : A.Branch (τ.comp σ) x e) (a : A) :
    ((u.branch τ x e).symm p).val (u a) = p.val a := by
  rw [← branch_apply, Equiv.apply_symm_apply]

end Change

end Cover

namespace Cover

variable {L : Line k} {A : Cover L} {ι : k →+* K} {x : Option K} {e : ℕ+}
  {a : A} {n : ℤ}

variable [CharZero k]

omit [CharZero k] in
@[simp] theorem chi_zero_index (a : A) : A.chi a 0 = 1 := by
  rw [chi, Nat.sub_zero, ← natDegree_charpoly A a, (A.monic_charpoly a).coeff_natDegree]
  simpa using L.poly_algebraMap 1

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Spectral
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sup norm of sections over a disk

The spectral norm is the sup norm over sheet values on the closed disk, omitting
punctures. Basic inequalities here, using regularity (integrality) to ensure boundedness.
Usually the target field is algebraically closed and nontrivially normed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Polynomial
open scoped NNReal

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type*} [NormedField Ω] (ι : k →+* Ω) (c : Ω) (r : ℝ)

def spectralAt (x : A) : ℝ :=
  max 0 (⨆ p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r}, ‖p.1 x‖)

/-- Sup norm on the unit disk. -/
def spectral : A → ℝ := A.spectralAt ι 0 1

variable {A ι c r}

section
variable (A ι c r)

@[simp] theorem spectralAt_neg (x : A) : A.spectralAt ι c r (-x) = A.spectralAt ι c r x := by
  simp [spectralAt]

@[simp] theorem spectral_neg (x : A) : A.spectral ι (-x) = A.spectral ι x :=
  spectralAt_neg ..

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_HolMat
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holonomic transport on a finite cover

Basic estimates: polynomial growth along direct edges; entries at algebraic
centers have algebraic Taylor series of linear jet height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Matrix KaehlerDifferential Filter Set
open scoped Topology

variable {k : Type} [Field k] {α : Type*}

section
variable {A : Type} [CommRing A] [Algebra k A] {ι : k →+* ℂ}
  {x y z x' y' : Sol ι A}

theorem regularHolonomy_cast (w : α → Ω[A⁄k]) (b : Bound) (γ : πpath x y)
    (hx : x' = x) (hy : y' = y) :
    regularHolonomy w b (γ.cast hx hy) = regularHolonomy w b γ := by
  subst x' y'; simp

variable [IsAnalyticCurve (Sol ι A)] [Finite α] [DecidableEq α]
  (w : α → Ω[A⁄k]) (n : ℕ)

/-- Transport by left multiplication on words. -/
def holMat (γ : πpath x y) : GL (Word α n) ℂ :=
  ((holonomy_isUnit (.fin n) (oneForm ι ∘ w) γ).map Series.leftMatrix).unit

theorem holMat_val (γ : πpath x y) :
    (holMat w n γ).val = Series.leftMatrix (regularHolonomy w (.fin n) γ) := rfl

@[simp] theorem holMat_cast (γ : πpath x y) (hx : x' = x) (hy : y' = y) :
    holMat w n (γ.cast hx hy) = holMat w n γ := by
  subst x' y'; simp

@[simp] theorem holMat_refl (x : Sol ι A) : holMat w n (.refl x) = 1 :=
  Units.ext (by rw [holMat_val, Units.val_one, regularHolonomy, holonomy_refl, map_one])

theorem holMat_trans (γ : πpath x y) (δ : πpath y z) :
    holMat w n (γ.trans δ) = holMat w n δ * holMat w n γ :=
  Units.ext (by simp [holMat_val, regularHolonomy, holonomy_trans])

@[simp] theorem holMat_symm (γ : πpath x y) :
    holMat w n γ.symm = (holMat w n γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← holMat_trans])

end

namespace Series
variable {R : Type*} [CommRing R] {n : ℕ} [Finite α] [DecidableEq α]
  (F : TWords R α n)

theorem leftMatrix_eq_of_append {v w : Word α n} {l : List α} (h : l ++ w.val = v.val) :
    leftMatrix F v w = F l := by
  rw [leftMatrix_apply, mul_apply _ _ v.2]
  rw [Finset.sum_eq_single_of_mem (l, w.val) (by simpa)]
  · rw [W_apply, ite_eq_left ⟨rfl, w.2⟩, mul_one]
  · rintro ⟨u, j⟩ hj hne
    rw [W_apply, ite_eq_right, mul_zero]
    rintro ⟨rfl, _⟩
    exact hne (Prod.ext (List.append_cancel_right ((mem_splits.mp hj).trans h.symm)) rfl)

theorem leftMatrix_eq_of_non_suffix {v w : Word α n}
    (h : ¬ w.val <:+ v.val) : leftMatrix F v w = 0 := by
  rw [leftMatrix_apply, mul_apply _ _ v.2]
  refine Finset.sum_eq_zero ?_
  rintro ⟨u, j⟩ hj
  rw [W_apply, ite_eq_right, mul_zero]
  rintro ⟨rfl, _⟩
  exact h ⟨u, mem_splits.mp hj⟩

end Series

namespace Cover

variable {L : Line k} (A : Cover L) {ι : k →+* ℂ}

instance instIsAnalyticCurve : IsAnalyticCurve (A.Pt ι) :=
  ⟨fun x => ⟨A.chart ι x, A.mem_chart_source ι x⟩⟩

open Analytic

lemma oneForm_eval {p : ℂ → A.Pt ι} {t : ℂ} (hp : HolAt p t) (w : Ω[A⁄k]) :
    (oneForm ι w).eval p t = p t (A.ω.symm w) * deriv (A.z ∘ p) t := by
  obtain ⟨a, rfl⟩ := A.ω.surjective w
  rw [LinearEquiv.symm_apply_apply, A.ω_apply, oneForm_eval_smul, oneForm_eval_D _ hp]
  rfl

variable (w : α → Ω[A⁄k]) (n : ℕ) (x : U (L.poles ι)) (a : A.Fiber ι x)

def directHol (t : ℂ) : TWords ℂ α n :=
  regularHolonomy w (.fin n) (A.lift (direct x (toU _ t)) a)

theorem directHol_nil (t) : A.directHol w n x a t [] = 1 :=
  holonomy_nil ..

theorem directHol_self : A.directHol w n x a x = 1 := by
  rw [directHol, toU_coe, direct_refl, A.lift_refl, regularHolonomy_cast, regularHolonomy]
  exact holonomy_refl ..

theorem directHol_deriv {t : ℂ} (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι))
    (i : α) {l : List α} (hl : l.length < n) :
    HasDerivAt (fun u => A.directHol w n x a u (i::l))
      (A.directSection x a t (A.ω.symm (w i)) * A.directHol w n x a t l) t := by
  have hp := A.holAt_directSection a h
  have hq : BranchAt (A.directSection x a) (fun u => A.lift (direct x (toU _ u)) a) t :=
    A.branch_directSection a h
  have hh := (holonomy_deriv_cons (b := .fin n) (oneForm ι ∘ w) _ i l hl).branch hp hq
  have hd : deriv (A.z ∘ A.directSection x a) t = 1 := by
    refine ((hasDerivAt_id t).congr_of_eventuallyEq ?_).deriv
    exact ((isOpen_U _).eventually_mem (h (right_mem_segment ..))).mono
      fun _ hu => A.z_directSection a hu
  rw [Function.comp_apply, A.oneForm_eval hp, hd, mul_one] at hh
  exact hh

theorem analytic_directHol {t : ℂ} (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι))
    (l : List α) : AnalyticAt ℂ (fun u => A.directHol w n x a u l) t := by
  by_cases hl : (Bound.fin n).Allows l.length
  · cases l with
    | nil => simp_rw [directHol_nil]; exact analyticAt_const
    | cons i l =>
      refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
      filter_upwards [eventually_segment_subset (isOpen_U _) h] with t ht
      exact (A.directHol_deriv w n x a ht i hl).differentiableAt
  · simp_rw [Series.apply_long _ hl]
    exact analyticAt_const

open PowerSeries FormalHol
variable {K K' : Type*} [Field K] [Field K'] {σ : k →+* K}

/-- Formal solution normalized at the ordinary point. -/
def holSeries (p : A.Pt σ) : TWords K⟦X⟧ α n :=
  frame n (fun i => A.taylor p (A.ω.symm (w i)))

theorem map_holSeries (p : A.Pt σ) (τ : K →+* K') :
    Series.map (PowerSeries.map τ) (A.holSeries w n p) = A.holSeries w n (p.map τ) := by
  unfold holSeries
  rw [map_frame]
  congr 1; ext1 i
  exact (A.taylor_map ..).symm

theorem taylor_directHol (l : List α) :
    taylorSeries x (fun u => A.directHol w n x a u l) = A.holSeries w n a.val l := by
  let F (l) := taylorSeries x (fun u => A.directHol w n x a u l)
  let H : TWords ℂ⟦X⟧ α n := Series.of F
  have he (l) : H l = F l := by
    by_cases h : (Bound.fin n).Allows l.length
    · exact Series.of_apply _ h
    · simp [Series.apply_long _ h, F]
  change F l = _
  suffices H = A.holSeries w n a.val by rw [←this, he]
  apply Flat.eq_frame
  · have h : segment ℝ (x : ℂ) x ⊆ U (L.poles ι) := by simp
    constructor
    · rw [he]; simp [F, directHol_nil]
    intro i l hl
    rw [he, he]
    dsimp only [F]
    have ht := (A.taylorSeries_eq_taylor ((isOpen_U _).eventually_mem x.property |>.mono
      fun _ hz => A.z_directSection a hz) (A.analytic_directSection a h) (A.ω.symm (w i)))
    simp only [directSection_coe, direct_refl, monodromy_refl, Equiv.refl_apply] at ht
    rw [←ht, ← taylorSeries_deriv, ← taylorSeries_fun_mul
      (A.analytic_directSection a h _) (A.analytic_directHol w n x a h _)]
    apply taylorSeries_congr
    filter_upwards [eventually_segment_subset (isOpen_U _) h] with t ht
    exact (A.directHol_deriv w n x a ht i hl).deriv
  · ext l
    simp [he, F, directHol_self]


theorem isUnit_holSeries (p : A.Pt σ) : IsUnit (A.holSeries w n p) :=
  Series.isUnit_iff.mpr (by rw [holSeries, aug_frame]; exact isUnit_one)

section

variable [Finite α] [DecidableEq α]

/-- Transport matrix, outward. -/
def forward (t : ℂ) : GL (Word α n) ℂ :=
  holMat w n (A.lift (direct x (toU _ t)) a)

theorem forward_val (t) :
    (A.forward w n x a t).val = Series.leftMatrix (A.directHol w n x a t) := rfl

theorem analytic_forward {t : ℂ} (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) (i j) :
    AnalyticAt ℂ (fun u => (A.forward w n x a u).val i j) t := by
  simp_rw [forward_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    simp_rw [Series.leftMatrix_eq_of_append _ he]
    exact A.analytic_directHol w n x a h _
  · simp_rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact analyticAt_const

def holMatSeries (p : A.Pt σ) : GL (Word α n) K⟦X⟧ :=
  ((A.isUnit_holSeries w n p).map Series.leftMatrix).unit

theorem holMatSeries_val (p : A.Pt σ) :
    (A.holMatSeries w n p).val = Series.leftMatrix (A.holSeries w n p) := rfl

theorem map_holMatSeries (p : A.Pt σ) (τ : K →+* K') :
    GeneralLinearGroup.map (PowerSeries.map τ) (A.holMatSeries w n p) =
      A.holMatSeries w n (p.map τ) := by
  apply Units.ext
  change (A.holMatSeries w n p).val.map (PowerSeries.map τ) = _
  rw [holMatSeries_val, Series.map_leftMatrix, map_holSeries, holMatSeries_val]

theorem taylor_forward (i j) :
    taylorSeries x (fun u => (A.forward w n x a u).val i j) =
      (A.holMatSeries w n a.val).val i j := by
  simp_rw [forward_val, holMatSeries_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    simp_rw [Series.leftMatrix_eq_of_append _ he, taylor_directHol]
  · simp [Series.leftMatrix_eq_of_non_suffix _ he]

open Arith

end

/-! ## Growth -/

open Kernel

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_RouteHol
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport and holomorphic endpoint series on a route
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Curves Matrix Arith Groups

lemma Groups.glEntries_inv {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (g : GL ι R) (v) :
    glEntries g⁻¹ v = glEntries g (!v.1, v.2) := by
  rcases v with ⟨_ | _, _⟩ <;> rfl

namespace Arc

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma taylorSeries_glEntries {x : ℂ} {g : ℂ → GL ι ℂ}
    {G : GL ι (PowerSeries ℂ)}
    (ha : ∀ i j, AnalyticAt ℂ (fun z => (g z).val i j) x)
    (ht : ∀ i j, taylorSeries x (fun z => (g z).val i j) = G.val i j)
    (v) : taylorSeries x (fun z => glEntries (g z) v) = glEntries G v := by
  rcases v with ⟨_ | _, i, j⟩
  · exact ht i j
  let M := Matrix.of fun i j => taylorSeries x (fun z => ((g z)⁻¹).val i j)
  change M i j = _
  suffices G.val * M = 1 by
    rw [← Units.inv_eq_of_mul_eq_one_right this]
    rfl
  have hb := analyticAt_GL_inv g ha
  ext a b : 1
  simp only [mul_apply, ← ht, M, of_apply]
  simp_rw [← taylorSeries_fun_mul (ha _ _) (hb _ _)]
  rw [← taylorSeries_fun_sum (fun _ _ => (ha _ _).fun_mul (hb _ _))]
  simp only [← mul_apply, Units.mul_inv, taylorSeries_const]
  simp [one_apply, apply_ite PowerSeries.C]

end

variable {k α V : Type} [Field k] [Finite α] [DecidableEq α] {L : Line k}
variable {A : Cover L} {n : ℕ}

open Curves.Series

omit [Finite α] [DecidableEq α] in
lemma revLen_lt {u v : Word α n} : revLen u < revLen v ↔ v.val.length < u.val.length := by
  have := u.length_le
  have := v.length_le
  unfold revLen
  omega

lemma tri_leftMatrix {R : Type} [CommRing R] (f : TWords R α n) (h : aug f = 1) :
    (leftMatrix f).BlockUnitriangular revLen :=
  (blockUnitriangular_leftMatrix f h).mono (fun _ _ hv => revLen_lt.mpr hv)

namespace Family

variable (F : Family A α V)

lemma p_tri [Curves.Perfect] [CurveTopo] (n) (v) (z) : (F.p n v z).val.BlockTriangular revLen := by
  intro i j h
  exact (F.b v).compGL_triangular F.basis n _ _ i j (revLen_lt.mp h)

variable {v : V} {x y : A.Pt (F.ι v)} (q : πpath x y)

lemma transport_tri (n) : (F.transport n v q).val.BlockUnitriangular revLen := by
  rw [transport, PathBasis.transportGL_same]
  exact tri_leftMatrix _ (by simp)

lemma holMat_tri (n) : (holMat F.ω n q).val.BlockUnitriangular revLen := by
  rw [holMat_val]
  exact tri_leftMatrix _ (by simp [regularHolonomy])

@[simp] lemma transport_symm (n) : F.transport n v q.symm = (F.transport n v q)⁻¹ :=
  PathBasis.transportGL_symm ..

namespace Route
variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}

lemma dR_transport [Curves.Perfect] [CurveTopo] (h : t.valid τ)
    (q : πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _)) :
    t.dR τ (F.transport n _ q) = holMat F.ω n q := by
  rw [Transition.dR, (R.dst h).period, (R.src h).period, transport, PathBasis.map_transportGL,
    mul_inv_eq_iff_eq_mul]
  apply Units.ext
  exact (F.b _).compGL_transport _ F.basis n _ q

variable (z : Sol (RingHom.id k) A)

/-- Endpoint series. -/
def hol : Hol (Word α n) := A.holMatSeries F.ω n (z.extend R.ρ)

lemma map_hol {B : Type} [Field B] (g : qbar →+* B) {j : k →+* B}
    (hj : ∀ e, g (R.ρ e) = j e) :
    GeneralLinearGroup.map (PowerSeries.map g) (R.hol z) =
      A.holMatSeries F.ω n (z.extend j) := by
  obtain rfl : g.comp R.ρ = j := RingHom.ext hj
  exact A.map_holMatSeries ..

end Route

/-- Projection of a marked point. -/
def mark (v : V) (z : Sol (RingHom.id k) A) : U (L.poles (F.ι v)) :=
  A.proj (F.ι v) (z.extend _)

/-- As a member of its fiber. -/
def pin (v : V) (z : Sol (RingHom.id k) A) : A.Fiber (F.ι v) (F.mark v z) :=
  ⟨z.extend _, rfl⟩

variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}

lemma Route.taylor_forward (h : t.valid τ) (z : Sol (RingHom.id k) A) (u) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries (A.forward F.ω n _ (F.pin (R.low τ) z) w) u) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) u) := by
  have hm := R.map_hol z (emb τ) (R.commute_low h)
  rw [taylorSeries_glEntries (A.analytic_forward _ _ _ _ (by simp)) (A.taylor_forward _ _ _ _)]
  rw [pin, ← hm, glEntries_map]
  rfl

end Family
end Arc
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Sheets
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite path sheets

Interfaces for arithmetic covers carrying concrete monodromy labels.

* `Cover.FrameSheets`: fibers labeled by full frames of truncated path
  modules (modulo any positive integer).
* `Line.PathSheets`: the characteristic path cover itself, with fibers
  identified with the actual images.

These are schemes over the original number field, with markings at all
complex points compatible with arbitrary Galois conjugation. Also includes
arithmetic splitting covers of polynomially bounded degree.

Both interfaces are assembly nodes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Series Matrix Function

variable {k : Type} [Field k] {L : Line k}

namespace Cover

/-- A finite étale cover over A, presented as a cover of the line and
a map. The tags label fibers over A as full sets of linear frames on
the truncated path module from a fixed basepoint. -/
structure FrameSheet (A : Cover L) (a : Sol (RingHom.id k) A) (α : Type)
    [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] where
  E : Cover L
  proj : A →ₐ[L.R] E
  tag {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) (u : E.Pt ι) : GL (Word α n) (ZMod m)
  bijective {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) :
    Bijective fun u => (pull proj u, tag b u)
  tag_tr {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) {u v : E.Pt ι} (p : ProPath u v) :
    tag b v = labelGL (b.proLabel (ZMod m) n (p.map (pullC proj ι))) * tag b u
  tag_conj {ι ι' : k →+* ℂ} (b : PathBasis (A.Pt ι) α) (b' : PathBasis (A.Pt ι') α)
      {σ : Gal(ℂ/ℚ)} {u : E.Pt ι} {u' : E.Pt ι'} (h : Sol.Conj σ u u') :
    tag b' u' = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (pull proj u) (a.extend ι') (pull proj u') σ) * tag b u
  split : ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧
    T.deg ≤ A.deg.factorial * m ^ (Nat.card (Word α n) ^ 2 * A.deg)

namespace FrameSheet

variable {A : Cover L} {a : Sol (RingHom.id k) A} {α : Type}
  [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

variable (s : A.FrameSheet a α n m)
  {ι : k →+* ℂ} (b b' : PathBasis (A.Pt ι) α)

def label (z : ℂ) :
    s.E.Fiber ι z ≃ A.Fiber ι z × GL (Word α n) (ZMod m) :=
  Equiv.ofBijective (fun u => (pullFiber s.proj u, s.tag b u.val)) (by
    constructor
    · intro u v h
      exact Subtype.ext ((s.bijective b).1 (congrArg (fun t => (t.1.val, t.2)) h))
    · rintro ⟨x, g⟩
      obtain ⟨u, h⟩ := (s.bijective b).2 (x.val, g)
      have hx : pull s.proj u = x.val := congrArg Prod.fst h
      have hz : s.E.z u = z := by rw [← z_pull s.proj, hx, x.property]
      have hg : s.tag b u = g := congrArg Prod.snd h
      exact ⟨⟨u, hz⟩, Prod.ext (Subtype.ext hx) hg⟩)

@[simp] theorem label_apply (z) (u : s.E.Fiber ι z) :
    s.label b z u = (pullFiber s.proj u, s.tag b u.val) := rfl

@[simp] theorem pullFiber_label_symm (z) (xg) :
    pullFiber s.proj ((s.label b z).symm xg) = xg.1 :=
  congrArg Prod.fst ((s.label b z).apply_symm_apply xg)

@[simp] theorem tag_label_symm (z) (xg) :
    s.tag b ((s.label b z).symm xg).val = xg.2 :=
  congrArg Prod.snd ((s.label b z).apply_symm_apply xg)

theorem tag_proMonodromy {x y : U (L.poles ι)} (p : ProPath x y) (u : s.E.Fiber ι x) :
    s.tag b (s.E.proMonodromy p u).val =
      labelGL (b.proLabel (ZMod m) n (A.proLift p (pullFiber s.proj u))) * s.tag b u.val := by
  rw [s.tag_tr b (s.E.proLift p u), proLift_pull]
  congr 2
  exact Subtype.ext (b.proBetti_cast ..).symm

theorem tag_monodromy_same {x y : U (L.poles ι)} (p : πpath x y) (u : s.E.Fiber ι x) :
    s.tag b (s.E.monodromy p u).val =
      b.transportGL (ZMod m) n b (a.extend ι) (A.lift p (pullFiber s.proj u)) * s.tag b u.val := by
  rw [← proMonodromy_of, tag_proMonodromy, proLift_of, PathBasis.transportGL_same_eq]
  congr 2
  apply Subtype.ext
  simp

end FrameSheet
end Cover

namespace Cover

variable (E : Cover L)

section
variable {M : Type} [CommRing M] {ι : k →+* M}

def fiberOfSolEq (x : Sol ι L.R) (z : M) (e : x L.t = z) :
    Sol x.toRingHom E ≃ E.Fiber ι z :=
  (Sol.restrictFiberEquiv E x).symm.trans <| Equiv.subtypeEquiv (.refl _) <|
    fun _ => ⟨fun h => (congrArg (fun v : Sol ι L.R => v L.t) h).trans e,
      fun h => L.sol_ext (h.trans e.symm)⟩

def fiberOfSol (x : Sol ι L.R) :
    Sol x.toRingHom E ≃ E.Fiber ι (x L.t) :=
  E.fiberOfSolEq x (x L.t) rfl

@[simp] theorem fiberOfSolEq_apply (x : Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e u).val a = u a := rfl

@[simp] theorem fiberOfSolEq_symm_apply (x : Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e).symm u a = u.val a := rfl

@[simp] theorem fiberOfSol_apply (x : Sol ι L.R) (u a) :
    (E.fiberOfSol x u).val a = u a := rfl

@[simp] theorem fiberOfSol_symm_apply (x : Sol ι L.R) (u a) :
    (E.fiberOfSol x).symm u a = u.val a := rfl

end

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_FiberMap
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps of fibers under change of point scalars
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {K K' : Type} [Field K] [Field K']
variable {ι : k →+* K} {x : K}

def pushFiber (σ : K →+* K') (p : A.Fiber ι x) : A.Fiber (σ.comp ι) (σ x) :=
  ⟨p.val.map σ, congrArg σ p.property⟩

@[simp]
theorem pushFiber_val (σ : K →+* K') (p : A.Fiber ι x) :
    (A.pushFiber σ p).val = p.val.map σ := rfl

theorem injective_pushFiber (σ : K →+* K') :
    Function.Injective (A.pushFiber σ (ι := ι) (x := x)) := by
  intro p q h
  exact Subtype.ext (Sol.ext fun a => σ.injective <|
    congrArg (fun p' : A.Fiber _ _ => p'.val a) h)


section

variable [IsAlgClosed K]

theorem bijective_pushFiber (σ : K →+* K') :
    Function.Bijective (A.pushFiber σ (ι := ι) (x := x)) := by
  apply (A.injective_pushFiber σ).bijective_of_nat_card_le
  cases isEmpty_or_nonempty (A.Fiber (σ.comp ι) (σ x))
  · simp
  next h =>
    obtain ⟨p⟩ := h
    have hp := (A.eval_isUnit p.val).ne_zero
    rw [p.property, ← Polynomial.hom_eval₂] at hp
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      A.card_fiber ((map_ne_zero_iff σ σ.injective).mp hp)]
    exact A.card_fiber_le _ _

/-- The map on fibers under extension of an algebraically closed point field. -/
def mapFiber (σ : K →+* K') :
    A.Fiber ι x ≃ A.Fiber (σ.comp ι) (σ x) :=
  Equiv.ofBijective _ (A.bijective_pushFiber σ)

@[simp]
theorem mapFiber_val (σ : K →+* K') (p : A.Fiber ι x) :
    (A.mapFiber σ p).val = p.val.map σ := rfl

theorem mapFiber_symm_apply (σ : K →+* K')
    (p : A.Fiber (σ.comp ι) (σ x)) (a : A) :
    σ (((A.mapFiber σ).symm p).val a) = p.val a :=
  congrArg (fun p' => p'.val a) ((A.mapFiber σ).apply_symm_apply p)

variable {ι' : k →+* K'} {x' : K'}

def mapFiberOf (σ : K →+* K') (h : σ.comp ι = ι') (hx : σ x = x') :
    A.Fiber ι x ≃ A.Fiber ι' x' := h ▸ hx ▸ A.mapFiber σ


@[simp]
theorem mapFiberOf_apply (σ : K →+* K') (h : σ.comp ι = ι') (hx : σ x = x')
    (p : A.Fiber ι x) (a : A) :
    (A.mapFiberOf σ h hx p).val a = σ (p.val a) := by
  subst ι' x'
  rfl

theorem mapFiberOf_symm_apply (σ : K →+* K') (h : σ.comp ι = ι') (hx : σ x = x')
    (p : A.Fiber ι' x') (a : A) :
    σ (((A.mapFiberOf σ h hx).symm p).val a) = p.val a := by
  subst ι' x'
  exact A.mapFiber_symm_apply σ p a

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_RouteLabels
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tags on the route and their Galois compatibility
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc.Family

open Curves Matrix Cover

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

section

variable (F : Family A α V) (s : A.FrameSheet F.a α n m)

/-- The point of the sheet cover labeled by u. -/
def label (v : V) (z : Sol (RingHom.id k) A) (u : Sheet (Word α n) m) :
    s.E.Fiber (F.ι v) (F.mark v z) :=
  (s.label (F.b v) _).symm (F.pin v z, u)

@[simp] lemma pullFiber_label (v z u) :
    pullFiber s.proj (F.label s v z u) = F.pin v z :=
  s.pullFiber_label_symm ..

@[simp] lemma tag_label (v z u) :
    s.tag (F.b v) (F.label s v z u).val = u :=
  s.tag_label_symm ..

lemma pull_label (v z u) :
    pull s.proj (F.label s v z u).val = z.extend (F.ι v) :=
  congrArg Subtype.val (F.pullFiber_label ..)

end

namespace Route

variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}

abbrev Spot (z : Sol (RingHom.id k) A) :=
  s.E.Fiber R.ρ (R.ρ (A.z z))

/-- Interpreting spots at a valid embedding. -/
def view (h : t.valid τ) (z : Sol (RingHom.id k) A) :
    R.Spot s z ≃ s.E.Fiber (F.ι (R.low τ)) (F.mark (R.low τ) z) :=
  s.E.mapFiberOf (emb τ) (RingHom.ext (R.commute_low h)) (R.commute_low h _)

lemma view_apply (h : t.valid τ) (z q b) :
    (R.view s h z q).val b = emb τ (q.val b) :=
  s.E.mapFiberOf_apply ..

/-- Algebraic marked tag, designated in the high frame. -/
def tag (z : Sol (RingHom.id k) A) (u : Sheet (Word α n) m) :
    R.Spot s z :=
  (s.E.mapFiberOf qbar.val.toRingHom (RingHom.ext R.commute_high) (R.commute_high _)).symm
    (F.label s R.high z u)

lemma tag_high (z u b) :
    ((R.tag s z u).val b : ℂ) = (F.label s R.high z u).val b :=
  s.E.mapFiberOf_symm_apply qbar.val.toRingHom
    (RingHom.ext R.commute_high) (R.commute_high (A.z z)) (F.label s R.high z u) b

lemma pull_tag (z u) : pull s.proj (R.tag s z u).val = z.extend R.ρ := by
  ext a
  rw [pull_apply, tag_high, ← pull_apply, pull_label]
  exact (R.commute_high _).symm

lemma view_tag (h : t.valid τ) {z e} (he : F.Reads R.high (R.low τ) τ z e)
    (u : Sheet (Word α n) m) :
    R.view s h z (R.tag s z u) =
      F.label s (R.low τ) z (e.orient τ m * u) := by
  have hc : Sol.Conj (liftGQ τ) (F.label s R.high z u).val
      (R.view s h z (R.tag s z u)).val := by
    intro b
    rw [← R.tag_high, ← coe_galRes, galRes_liftGQ, R.view_apply, emb_apply]
  have hp : pull s.proj (R.view s h z (R.tag s z u)).val = z.extend _ := by
    ext a
    rw [pull_apply, view_apply, ← pull_apply, pull_tag]
    exact R.commute_low h _
  apply Subtype.ext
  apply (s.bijective (F.b (R.low τ))).injective
  dsimp only
  rw [s.tag_conj (F.b R.high) _ hc, hp, pull_label, pull_label, tag_label, tag_label, he.orient]
  rfl

lemma tag_low (h : t.valid τ) {z e} (he : F.Reads R.high (R.low τ) τ z e) (u b) :
    emb τ ((R.tag s z u).val b) =
      (F.label s (R.low τ) z (e.orient τ m * u)).val b := by
  rw [← R.view_tag s h he, view_apply]

variable (g : GK t.K)

lemma ρ_fixed (a) : (g : GQ) (R.ρ a) = R.ρ a :=
  g.property ⟨_, R.ρ_mem a⟩

def spotsPerm (z) : Equiv.Perm (R.Spot s z) :=
  s.E.mapFiberOf (g : GQ).toAlgHom.toRingHom (RingHom.ext (R.ρ_fixed g)) (R.ρ_fixed g _)

end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Transfer
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer kernels with controlled Taylor coefficients

The `Transfer` structure packages two families of regular functions on the open curve
which give mutually dual bases at every ordinary point. The kernel identifies the space
on a fiber with the constant space based on a **slot** fiber, at one fixed ordinary
value. We build transfers with controlled *kernel* (not necessarily controlled bases).

This file: definitions, properties, and the statements to be proved.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k}
open PowerSeries Arith Filter
open scoped Classical Topology

/-- Dual bases. Orthogonality imposed over all algebraically closed point fields. -/
structure Transfer (A : Cover L) where
  u : Bool → Fin A.deg → A
  dual {E : Type} [Field E] [IsAlgClosed E] (ι : k →+* E) {x : E}
      (hx : L.d.eval₂ ι x ≠ 0) (b : Bool) (i j : Fin A.deg) :
    ∑ p : A.Fiber ι x, p.val (u b i) * p.val (u (!b) j) = if i = j then 1 else 0

namespace Transfer

variable {A : Cover L} (T : A.Transfer)

section Ring

variable {R : Type} [CommRing R] {ι : k →+* R}

/-- Transfer kernel with direction. With `q` a slot and `p` over a current base point:
* `T.K true p q`: write p to q
* `T.K false p q`: read p from q.

In either case we vary the first argument for Taylor expansion. -/
def K (b : Bool) (p q : A.Pt ι) : R :=
  ∑ i, p (T.u b i) * q (T.u (!b) i)

theorem K_swap (b : Bool) (p q : A.Pt ι) :
    T.K b p q = T.K (!b) q p := by
  simp [K, mul_comm]

/-- The Taylor series of the kernel in its first argument. -/
def series (b : Bool) (p q : A.Pt ι) : PowerSeries R :=
  ∑ i, A.taylor p (T.u b i) * C (q (T.u (!b) i))

theorem coeff_series (b : Bool) (p q : A.Pt ι) (n : ℕ) :
    coeff n (T.series b p q) =
      ∑ i, p (A.hasse n (T.u b i)) * q (T.u (!b) i) := by
  simp [series, coeff_taylor]

@[simp]
theorem constantCoeff_series (b : Bool) (p q : A.Pt ι) :
    constantCoeff (T.series b p q) = T.K b p q := by
  simpa [K] using T.coeff_series b p q 0

variable {R' : Type} [CommRing R'] (σ : R →+* R') {ι' : k →+* R'}

theorem map_series_of (b : Bool) (p q : A.Pt ι) (p' q' : A.Pt ι')
    (hp : ∀ a, σ (p a) = p' a) (hq : ∀ a, σ (q a) = q' a) :
    PowerSeries.map σ (T.series b p q) = T.series b p' q' := by
  ext
  simp [coeff_series, hp, hq]

end Ring

section Point

variable {E : Type} [Field E] [IsAlgClosed E] {ι : k →+* E} {x : E}

def evalMat (b : Bool) (ι : k →+* E) (x : E) : Matrix (A.Fiber ι x) (Fin A.deg) E :=
  Matrix.of fun p i => p.val (T.u b i)

theorem transpose_mul_evalMat (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) :
    (T.evalMat b ι x).transpose * T.evalMat (!b) ι x = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact T.dual _ hx b i j

theorem evalMat_mul_transpose (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) :
    T.evalMat b ι x * (T.evalMat (!b) ι x).transpose = 1 := by
  rw [Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFinOfCardEq (A.card_fiber hx))]
  simpa using T.transpose_mul_evalMat (!b) hx

theorem K_same (b : Bool) (p q : A.Fiber ι x) :
    T.K b p.val q.val = if p = q then 1 else 0 := by
  have hx := (A.eval_isUnit p.val).ne_zero
  rw [p.property] at hx
  change (T.evalMat b ι x * (T.evalMat (!b) ι x).transpose) p q = _
  rw [T.evalMat_mul_transpose b hx, Matrix.one_apply]

theorem sum_K_K (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) (p r : A.Pt ι) :
    ∑ q : A.Fiber ι x, T.K b p q.val * T.K b q.val r = T.K b p r := by
  let l : Matrix Unit (Fin A.deg) E := Matrix.of fun _ i => p (T.u b i)
  let m : Matrix (Fin A.deg) Unit E := Matrix.of fun i _ => r (T.u (!b) i)
  have hinv := T.transpose_mul_evalMat (!b) hx
  rw [Bool.not_not] at hinv
  change ((l * (T.evalMat (!b) ι x).transpose) * (T.evalMat b ι x * m)) () () =
    (l * m) () ()
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ m, hinv, Matrix.one_mul]

/-- Orthogonality, contracting over slots. -/
theorem sum_slot (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) {y : E} (p r : A.Fiber ι y) :
    ∑ q : A.Fiber ι x, T.K b p.val q.val * T.K (!b) r.val q.val =
      if p = r then 1 else 0 := by
  simp_rw [K_swap T (!b) r.val, Bool.not_not]
  rw [T.sum_K_K b hx, K_same]

/-- Orthogonality, contracting over varying-point sheets. -/
theorem sum_sheet (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) {y : E} (p r : A.Fiber ι y) :
    ∑ q : A.Fiber ι x, T.K b q.val p.val * T.K (!b) q.val r.val =
      if p = r then 1 else 0 := by
  simp_rw [K_swap T b _ p.val]
  rw [T.sum_K_K (!b) hx, K_same]

end Point

section Complex

variable {ι : k →+* ℂ} {p : ℂ → A.Pt ι} {x : ℂ}

theorem analyticAt_K (hp : ∀ a, AnalyticAt ℂ (fun z => p z a) x)
    (b : Bool) (q : A.Pt ι) :
    AnalyticAt ℂ (fun z => T.K b (p z) q) x := by
  unfold K
  fun_prop

theorem taylorSeries_K (hz : ∀ᶠ z in 𝓝 x, A.z (p z) = z)
    (hp : ∀ a, AnalyticAt ℂ (fun z => p z a) x) (b : Bool) (q : A.Pt ι) :
    taylorSeries x (fun z => T.K b (p z) q) = T.series b (p x) q := by
  unfold K series
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylorSeries_fun_mul (hp _) analyticAt_const, taylorSeries_const,
      A.taylorSeries_eq_taylor hz hp]
  · exact fun i _ => (hp _).mul analyticAt_const

end Complex

/-- Taylor coefficient index set. Points p range over a finite set of
fibers; slots range over one fixed fiber. Coefficients from 0 to m inclusive. -/
abbrev Idx (A : Cover L) (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ) :=
  (Σ x : Z, A.Fiber ρ x.val) × A.Fiber ρ (ρ a) × Bool × Fin (m+1)

def coeffs (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ) :
    Idx A ρ a Z m → qbar
  | (⟨_,p⟩,q,b,i) => coeff i.val (T.series b p.val q.val)

end Transfer

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_TransferChart
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.change_one _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.change_zero _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm_symm _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.refl_inv _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.refl_mat _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.refl_symm _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.symm_inv _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.symm_mat _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.symm_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinate charts from transfer kernels

Coordinates for fibers in terms of slots in a fixed fiber. We also
give a rescaled transfer estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Matrix MatrixApprox Kernel Filter Arith
open Real (log exp)

variable {k : Type} [Field k] {L : Line k} {A : Cover L}

namespace Transfer

variable (T : A.Transfer)

section
variable {ι : k →+* ℂ} {S : Type} [Fintype S]

def chart {w : U (L.poles ι)} (e : S ≃ A.Fiber ι w) (x : U (L.poles ι)) :
    Coord S (A.Fiber ι x) ℂ where
  mat := Matrix.of fun s p => T.K true p.val (e s).val
  inv := Matrix.of fun p s => T.K false p.val (e s).val
  mat_inv := by
    intro d
    ext i j
    rw [one_apply, mul_apply]
    simpa using T.sum_sheet true (L.eval_isUnit_coe ι x).ne_zero (e i) (e j)
  inv_mat := by
    intro d
    ext i j
    rw [one_apply, mul_apply, ← Equiv.sum_comp e.symm]
    by_cases h : i = j <;> simpa [h] using T.sum_slot false (L.eval_isUnit_coe ι w).ne_zero i j

lemma analytic_K_direct (b) (x : U (L.poles ι)) (p : A.Fiber ι x) (q : A.Pt ι) :
    AnalyticAt ℂ (fun z => T.K b (A.directSection x p z) q) (x : ℂ) :=
  T.analyticAt_K (A.analytic_directSection p (by simp)) b q

lemma taylor_K_direct (b) (x : U (L.poles ι)) (p : A.Fiber ι x) (q : A.Pt ι) :
    taylorSeries x (fun z => T.K b (A.directSection x p z) q) = T.series b p.val q := by
  rw [T.taylorSeries_K _ (A.analytic_directSection p (by simp))]
  · rw [directSection_coe, direct_refl, monodromy_refl]; rfl
  · filter_upwards [(isOpen_U _).eventually_mem x.property] with z hz
    exact A.z_directSection p hz

end

/-- Transfer estimates in terms of the external scale n. -/
structure Bound (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (n : ℕ) (C H : ℝ) : Prop where
  height (m : ℕ) : affineHeight (T.coeffs ρ a Z m) ≤ H + C * m * log n
  core {ι : k →+* ℂ} {x : U (L.poles ι)} (b)
    (p : A.Fiber ι x) (q : A.Fiber ι (ι a)) {r : ℝ}
    (hr : 0 ≤ r) (hx : InCore (exp r) x) :
    ‖T.K b p.val q.val‖ ≤ exp (H + C * r)

lemma Bound.chart_small {ρ a Z n C H} {T : A.Transfer} (h : T.Bound ρ a Z n C H)
    {ι : k →+* ℂ} {S : Type} [Fintype S] {w : U (L.poles ι)} (hw : (w : ℂ) = ι a)
    (e : S ≃ A.Fiber ι w) {x : U (L.poles ι)} {r : ℝ}
    (hr : 0 ≤ r) (hx : InCore (exp r) x) :
    (T.chart e x).Small (H + C * r) :=
  let q (s) : A.Fiber ι (ι a) := ⟨(e s).val, (e s).property.trans hw⟩
  ⟨fun s p => h.core true p (q s) hr hx, fun p s => h.core false p (q s) hr hx⟩

end Transfer

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_RouteScene
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic slot and embedding scenes on the route

Take the modular frame cover and a transfer kernel. Slots are the
spots at the source-coordinate fiber. At each embedding of interest
we have a terrain on this slot, using the transfer kernel for coordinates
and lifting and transporting along paths. We verify all the gauges,
match with the tags to produce the scene for the given path.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc.Family

open Curves Matrix Cover

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

open Filter MatrixApprox Kernel Continuation Groups
open Real (exp)

def EdgeBound (F : Family A α V) (n : ℕ) (v : V) (C : ℝ) : Prop :=
  ∀ {x y : U (L.poles (F.ι v))} {r} (u : A.Fiber (F.ι v) x),
    1 ≤ r → Edge (exp r) x y →
      MatSmall (C * r) (holMat F.ω n (A.lift (direct x y) u)).val

namespace Route

variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}


def centers : Finset qbar := {R.ρ (A.z R.x), R.ρ (A.z R.y)}

variable (T : s.E.Transfer) {C H : ℝ}

abbrev Tame (C H : ℝ) :=
  T.Bound R.ρ (A.z R.x) R.centers m C H

def slot : Slot (Word α n) m where
  S := R.Spot s R.x
  write := Matrix.of fun i u => T.series true (R.tag s R.x u).val i.val
  read := Matrix.of fun u i => T.series false (R.tag s R.y u).val i.val

variable (h : t.valid τ)

def terrain (h : t.valid τ) :
    Terrain (Word α n) (R.slot s T).S (L.poles (F.ι (R.low τ))) where
  F x := s.E.Fiber (F.ι (R.low τ)) x
  chart := T.chart (R.view s h R.x)
  act p := s.E.monodromy p
  tr p u := holMat F.ω n (A.lift p (pullFiber s.proj u))

lemma moderate (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C) :
    (R.terrain s T h).Moderate t.grade C H where
  refl := s.E.monodromy_refl
  trans p q := Equiv.ext (s.E.monodromy_trans p q)
  refl_tr x u := by
    simp only [terrain, lift_refl, holMat_cast, holMat_refl]
  trans_tr p q u := by
    change holMat F.ω n (A.lift _ (pullFiber s.proj u)) =
      holMat F.ω n (A.lift q (pullFiber s.proj (s.E.monodromy p u))) * holMat F.ω n (A.lift p _)
    erw [lift_trans, holMat_cast, holMat_trans, ← monodromy_pull]
  upper p u := by rw [R.grade]; exact F.holMat_tri _ _
  analytic_write x u i := T.analytic_K_direct true x u (R.view s h _ i).val
  analytic_read x u i := T.analytic_K_direct false x u (R.view s h _ i).val
  analytic x u := A.analytic_forward F.ω n x (pullFiber s.proj u) (by simp)
  chart_small hr hx := ht.chart_small rfl (R.view s h _) (zero_le_one.trans hr) hx
  tr_small u := he (pullFiber s.proj u)

omit [NeZero m] in
lemma transportGL_cast {v : V} {x y x' y' : A.Pt (F.ι v)}
    (p : πpath x y) (hx : x' = x) (hy : y' = y) (a) :
    (F.b v).transportGL (ZMod m) n (F.b v) a (p.cast hx hy) =
    (F.b v).transportGL (ZMod m) n (F.b v) a p := by
  subst x' y'; simp

def entrance (τ : GQ) (z : Sol (RingHom.id k) A) (e : Endpoint (Word α n))
    (u : Sheet (Word α n) m) :=
  F.label s (R.low τ) z (e.orient τ m * u)

variable (p : πpath (F.mark (R.low τ) R.x) (F.mark (R.low τ) R.y))

section

variable [Curves.Perfect] [CurveTopo]

lemma matches_projection
    (q : πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _))
    (hq : q.map (A.projC _) = p) :
    (R.terrain s T h).Match (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p
      (F.transport n _ q) := by
  have hs : q.map (A.projC _) = p.cast rfl rfl := by simpa using hq
  have hl := A.lift_unique p (F.pin _ _) (F.pin _ _) q hs
  have hm := A.monodromy_eq p (F.pin _ _) (F.pin _ _) q hs
  constructor
  · intro u
    change holMat F.ω n (A.lift p (pullFiber s.proj (F.label s _ R.x _))) = _
    erw [pullFiber_label, hl, holMat_cast]
    exact (R.dR_transport h q).symm
  · intro u' u
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) ↔ _
    rw [← (s.label (F.b (R.low τ)) _).injective.eq_iff,
      FrameSheet.label_apply, FrameSheet.label_apply,
      ← monodromy_pull, FrameSheet.tag_monodromy_same, pullFiber_label, pullFiber_label,
      tag_label, tag_label, hl, Prod.mk.injEq, and_iff_right hm.symm]
    erw [transportGL_cast (F := F) (n := n) (m := m) q _ _ _]
    rw [Transition.step, transport, PathBasis.map_transportGL, mul_assoc, mul_assoc,
      eq_inv_mul_iff_mul_eq]

lemma matches_or :
     (∀ u' u, R.entrance s τ R.y t.dst u' ≠
        (R.terrain s T h).act p (R.entrance s τ R.x t.src u)) ∨
      ∃ g ∈ t.moves τ, (R.terrain s T h).Match
        (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p g := by
  by_cases he : A.monodromy p (F.pin _ R.x) = F.pin _ R.y
  · let q := (A.lift p (F.pin _ R.x)).cast rfl (congrArg Subtype.val he.symm)
    right
    refine ⟨_, R.moves h q, R.matches_projection s T h p q ?_⟩
    change q.map _ = _
    dsimp only [q]
    rw [Path.Homotopic.Quotient.map_cast, proj_lift, Path.Homotopic.Quotient.cast_cast]
    change p.cast rfl rfl = p
    simp
  · left
    intro u' u e
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) at e
    have := congrArg (pullFiber s.proj) e.symm
    rw [← monodromy_pull, pullFiber_label, pullFiber_label] at this
    exact he this

end

lemma taylor_local (z e u v) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries ((R.terrain s T h).localMat _ (R.entrance s τ z e u) w) v) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) v) := by
  change taylorSeries _
    (fun w => glEntries (A.forward F.ω n _ (pullFiber s.proj (F.label s _ z _)) w) v) = _
  rw [pullFiber_label]
  exact R.taylor_forward h z v

lemma taylor_write (i u) :
    taylorSeries (F.mark (R.low τ) R.x)
      ((R.terrain s T h).localWrite _ (R.entrance s τ R.x t.src u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).write i u) :=
  (T.taylor_K_direct true _ _ _).trans (T.map_series_of (emb τ) true _ _ _ _
    (R.tag_low s h (R.src h) u) (fun b => (R.view_apply s h _ i b).symm)).symm

lemma taylor_read (u i) :
    taylorSeries (F.mark (R.low τ) R.y)
      ((R.terrain s T h).localRead _ (R.entrance s τ R.y t.dst u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).read u i) :=
  (T.taylor_K_direct false _ _ _).trans (T.map_series_of (emb τ) false _ _ _ _
    (R.tag_low s h (R.dst h) u) (fun b => (R.view_apply s h _ i b).symm)).symm

def linePath (v) : πpath (F.mark v R.x) (F.mark v R.y) :=
  (R.γ v).map (A.projC _)

def scene [Curves.Perfect] [CurveTopo] (h : t.valid τ)
    (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C)
    {B δ : ℝ} (hg : Geometry (L.poles (F.ι (R.low τ))) B)
    {l : ℕ} {w : ℕ → qbar} {z : ℕ → U (L.poles (F.ι (R.low τ)))}
    (hw : ∀ i, emb τ (w i) = z i) (hc : Chain B δ l z)
    (hz : Traces (R.linePath (R.low τ)) l z) :
    (R.slot s T).Scene t (R.hol R.x) (R.hol R.y)⁻¹ τ B δ l w C H where
  A := _
  geom := hg
  T := R.terrain s T h
  moderate := R.moderate s T h ht he
  x := _
  y := _
  a := R.entrance s τ R.x t.src
  b := R.entrance s τ R.y t.dst
  z := z
  chain := hc
  base := hw
  path := _
  traces := hz
  target e := by
    have hg' : t.target = F.transport n (R.low τ) (R.γ _) := by rw [R.target, e, low_one]
    rw [hg']
    exact R.matches_projection s T h _ _ rfl
  moves p := R.matches_or s T h p
  write := R.taylor_write s T h
  read := R.taylor_read s T h
  hol := R.taylor_local s T h R.x t.src
  hol' u v := by
    simp only [glEntries_inv]
    exact R.taylor_local s T h R.y t.dst u _

end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_SlotGate
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The scalar arithmetic gate

Once prepared, slot data define the arithmetic gate of the arc for every
base length, independently of the representation (and even of the desired
secondary precision). This file has its invariance, height estimate, and how
it transforms algebraically in the presence of a representation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves.Continuation
open scoped Classical Kronecker

/-! ## Wrapping a bare jet transfer in power series -/

section

variable {S H R : Type*} [Fintype S] [CommRing R] {m l : ℕ}

def wrap (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R) : Matrix (H × Fin m) (H × Fin l) R :=
  jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w

end

/-! ## Slot gate -/

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} [NeZero n]

namespace Slot

def gate (s : Slot ι n) (m l : ℕ) (w : ℕ → qbar) :=
  wrap s.write s.read (tau m l w)

variable {s : Slot ι n} {t : Transition ι} {w : ℕ → qbar} {C H : ℝ}

def lifted (σ : GQ) (h : Hol ι) : GL ι (PowerSeries ℂ) :=
  GeneralLinearGroup.map (PowerSeries.map (emb σ)) h

open Real (log exp)

end Slot
end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Scene
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Arc.run_one _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running a test on a scene

Apply the test representation blockwise over the terrain. This gives a
display whose full tag-to-tag transfer is exactly dressing of the arithmetic
gate, by the Taylor series property.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (exp log)
open scoped Classical Kronecker MvPolynomialNorm

variable {ι J : Type} [DecidableEq ι] [Fintype ι]
variable {gr : ι → ℕ} {C H : ℝ}

/-! ## Analyticity and norm for test representations -/

lemma analytic_entries {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (v) : AnalyticAt ℂ (fun z => glEntries (f z) v) x := by
  rcases v with ⟨_|_,i,j⟩
  · exact hf i j
  · exact analyticAt_GL_inv f hf i j

lemma analytic_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (p : Poly ι J) (i j) :
    AnalyticAt ℂ (fun z => run p (f z) i j) x := by
  simp_rw [run_apply]
  exact .aeval_mvPolynomial (analytic_entries hf) _

variable {d : ℕ} [Fintype J] [DecidableEq J] {p : Poly ι J}

/-! ## On a moderate terrain -/

namespace Terrain

variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A}

def test (T : Terrain ι S A) (p : Poly ι J) : Wreath T.F S J where
  chart := T.chart
  act := T.act
  block q i := run p (T.tr q i)

namespace Moderate
variable (h : T.Moderate gr C H)
include h

lemma tr_inv (q : πpath x y) (i) :
    T.tr q.symm (T.act q i) = (T.tr q i)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.trans_tr, Path.Homotopic.Quotient.trans_symm, h.refl_tr]

lemma analytic_inv (x u i j) :
    AnalyticAt ℂ (fun z => (T.localMat x u z)⁻¹.val i j) (x : ℂ) :=
  analyticAt_GL_inv _ (h.analytic x u) i j

lemma test_sound (hp : Test gr d p) : (T.test p).Sound where
  refl := h.refl
  trans := h.trans
  refl_block x i := by simp [test, h.refl_tr, hp.one]
  trans_block q q' i := by
    simp only [test]
    rw [h.trans_tr, hp.mul _ _ (h.upper _ _) (h.upper _ _)]
  analytic_chart x s i := h.analytic_write x i s
  analytic_block x i := analytic_run (h.analytic x i) p
  analytic_chart_rev := h.analytic_read
  analytic_block_rev x i a b := by
    simp only [test, h.tr_inv]
    exact analytic_run (h.analytic_inv x i) p a b

end Moderate
end Terrain

namespace Slot.Scene

variable {n : ℕ} [NeZero n] {t : Transition ι} {s : Slot ι n} {h h' : Hol ι}
    {σ : GQ} {R δ : ℝ} {l : ℕ} {w : ℕ → qbar}

variable (P : s.Scene t h h' σ R δ l w C H)

def D (p : Poly ι J) := (P.T.test p).display

lemma sound (hp : Test t.grade d p) : (P.D p).Sound :=
  (P.moderate.test_sound hp).display

def ins (p : Poly ι J) : Matrix (s.S × J) (Sheet ι n × J) ℂ :=
  (P.D p).ins (Prod.map P.a id)

def out (p : Poly ι J) : Matrix (Sheet ι n × J) (s.S × J) ℂ :=
  (P.D p).out (Prod.map P.b id)

def thru (p : Poly ι J) (q : πpath P.x P.y) : Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  ((P.D p).move q).submatrix (Prod.map P.b id) (Prod.map P.a id)

/-! ## Growth bounds -/

end Slot.Scene
end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Mv
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height and size of multivariate polynomials

* `MvSize`: bound on degree, degree of the coefficient field, and
  joint affine height.
* Height of a product.
* Size of a determinant (entries with a common coefficient pool).
* From individual to joint sizes.
* Basic evaluation upper bound.
* Integer version `IntMvSize`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Real

variable {ι κ τ : Type*}

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

@[mk_iff mvSize_iff] structure MvSize (d e h : ℝ) (f : MvPolynomial ι K) : Prop where
  deg : f.totalDegree ≤ d
  extDeg : jointDegree f.coeff ≤ e
  height : affineHeight f.coeff ≤ h

/-! ## Reindexing -/

/-! ## Products -/

/-! ## Determinants -/

/-! ## Individual bounds -/

/-! ## Evaluation upper bounds -/

/-! ## Integer coefficients -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

/-- Local radius of a fractional ideal: the maximum absolute value it attains. -/
def radius : FracIdeal K →*₀ ℝ where
  toFun I := if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero' := ite_eq_left rfl
  map_one' := by rw [ite_eq_right one_ne_zero, count_one, neg_zero, zpow_zero]
  map_mul' I J := by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [ite_eq_right (mul_ne_zero hI hJ), ite_eq_right hI, ite_eq_right hJ, count_mul K v hI hJ,
      neg_add, zpow_add₀ v.step_pos.ne']

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Projective_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subspace theorem for curve periods: statements

Integer version: thm:subspace.
Projective version: thm:projective.
See `CurvePeriods.Projective.Defs` for conventions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

def PeriodComplex : IntermediateField ℚ ℂ :=
  Curves.periodField.restrictScalars ℚ

def PeriodReal : IntermediateField ℚ ℝ :=
  PeriodComplex.comap (algebraMap ℝ ℂ).toRatAlgHom

attribute [local instance] Arith.primes_fact

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharp approximation for periods: statements

For the conditional counting theorem (including targets at finite
places) see also `Count.IntegerCount` in `Approx.Plan`.
For concrete examples not mentioning the period field, see also
`Approx.Defs`.
-/

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Approx

def PeriodRank : Prop := RankLaw PeriodReal

def PeriodLists : Prop := ListLaw PeriodReal

def PeriodRealLaw : Prop := RealLaw PeriodReal

end Approx

/-! ## Auxiliary inputs -/

namespace Approx

open scoped ComplexConjugate

def PiPeriod : Prop := Real.pi ∈ PeriodReal

end Approx

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arms (paper 6)

Interface between the curve-theoretic source of comparisons, the loop gate, and
the arithmetic exchange proof. An `Arm` is a comparison equipped with a family
of elementary "loop actions", and additional modular data for transporting
sheet labels across embeddings.

Ultimately we need comparisons assembled by tensor products and sums. They
have loop actions coming from *a single factor each*, embedded in a bigger
matrix space; simultaneously we embed the modular position groups. To permit
a loop-gate proof independent of the precise details of the assembly, we give
the notion `Repeat` and ask for the gate for a primitive loop uniformly for
every `Repeat`.

Every construction, including the modular data, is made over a single base
number field `K`, enlarged at the outset to contain the fields for all the
relevant curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open NumberField Arith
open scoped Matrix

/-! ## Repetition of an action -/

section
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Expand a matrix action faithfully, using individual entries and constants.
Think of repeating the action in several blocks, and identity on the rest.
We ask separately for the few relevant properties, to simplify composition.
Index sets `n m` are graded by `a b`. -/
structure Repeat (a : n → ℕ) (b : m → ℕ) where
  /-- Lift the action to the larger space. -/
  lift : ∀ {R : Type} [CommRing R], Matrix n n R → Matrix m m R
  /-- Each entry either agrees with the identity matrix, or copies an entry. -/
  entry (i j : m) :
    (∀ {R : Type} [CommRing R] (M : Matrix n n R), lift M i j = (1 : Matrix m m R) i j) ∨
    (∃ k l, ∀ {R : Type} [CommRing R] (M : Matrix n n R), lift M i j = M k l)
  lift_one {R : Type} [CommRing R] : lift (1 : Matrix n n R) = 1
  lift_mul {R : Type} [CommRing R] (M N : Matrix n n R) : lift (M * N) = lift M * lift N
  lift_injective {R : Type} [CommRing R] : Function.Injective (lift (R := R))
  lift_tri {R : Type} [CommRing R] {M : Matrix n n R} :
    M.BlockUnitriangular a → (lift M).BlockUnitriangular b

namespace Repeat

variable {a : n → ℕ} {b : m → ℕ} (r : Repeat a b) {R S : Type} [CommRing R] [CommRing S]

attribute [simp] lift_one

def liftHom : Matrix n n R →* Matrix m m R where
  toFun := r.lift
  map_one' := r.lift_one
  map_mul' := r.lift_mul

lemma isUnit_lift {M : Matrix n n R} (h : IsUnit M) : IsUnit (r.lift M) :=
  h.map r.liftHom

lemma lift_inv {M : Matrix n n R} (h : IsUnit M) : r.lift M⁻¹ = (r.lift M)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← r.lift_mul, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp h), r.lift_one]

/-- Group embedding. -/
def liftGL : GL n R →* GL m R := Units.map r.liftHom

@[simp] lemma coe_liftGL (M : GL n R) :
    (r.liftGL M : Matrix m m R) = r.lift (M : Matrix n n R) := rfl

end Repeat
end

/-! ## Arms -/

variable (K n : Type) [Field K] [Fintype n] [DecidableEq n]

/-- Loop armament on a comparison. The orbit span under words lets the exchange
synthesize arbitrary integral phase translations; the unit vectors alone
would not in general span. The underlying action notion is matrix-theoretic:
no algebra structure or Hopf operations are required. -/
structure Arm where
  cmp : Comparison K n
  /-- Reverse length grading (so loops act strictly upper-unitriangular). -/
  grade : n → ℕ
  tri (v) : (cmp.mat v).BlockTriangular grade
  /-- Each archimedean place has a collection of elementary loops (integer matrices). -/
  loop : InfinitePlace K → Set (Matrix n n ℤ)
  loop_tri {v g} : g ∈ loop v → g.BlockUnitriangular grade
  loop_inv {v g} : g ∈ loop v → g⁻¹ ∈ loop v
  /-- Modular orientation from the high embedding (taken as inclusion, over v)
  to the low σ; only used for σ fixing i. -/
  orient (v : InfinitePlace K) (σ : qbar →+* ℂ) (t : ℕ) [NeZero t] :
    Matrix n n (ZMod t)
  orient_unit (v σ t) [NeZero t] : IsUnit (orient v σ t)
  orient_high (v t) [NeZero t] : orient v (algebraMap qbar ℂ) t = 1
  /-- A set of "unit" vectors. -/
  units : Set (n → ℤ)
  fixed {a} : a ∈ units → ∀ v, cmp.mat v *ᵥ (fun j => (a j : ℂ)) = fun j => (a j : ℂ)
  orient_fixed {a} : a ∈ units → ∀ v σ t [NeZero t],
    orient v σ t *ᵥ (fun j => (a j : ZMod t)) = fun j => (a j : ZMod t)
  /-- Span under loop words, integrally. We allow the loop set to be empty
  (useful to realize trivial comparisons). -/
  span (v) : Submodule.span ℤ {x : n → ℤ |
      ∃ l : List (Matrix n n ℤ), (∀ g ∈ l, g ∈ loop v) ∧
      ∃ a ∈ units, l.prod *ᵥ a = x} = ⊤

variable {K n} {m : Type} [Fintype m] [DecidableEq m]

/-- A repetition respecting comparison of matrix actions and orientation. -/
structure ArmRepeat (A : Arm K n) (B : Arm K m) extends Repeat A.grade B.grade where
  lift_cmp (v M) : lift (A.cmp.mat v * M * (A.cmp.mat v)⁻¹) =
    B.cmp.mat v * lift M * (B.cmp.mat v)⁻¹
  /-- Transporting low sheet labels back to the high frame commutes with lifting. -/
  lift_orient (v σ t) [NeZero t] (M) :
    lift ((A.orient v σ t)⁻¹ * M * A.orient v σ t) =
      (B.orient v σ t)⁻¹ * lift M * B.orient v σ t

/-- Class of primitive arms (possibly depending on base field and orientation). -/
structure ArmClass where
  mem : ∀ {K : Type} [Field K] [NumberField K], RootI K →
        ∀ {n : Type} [Fintype n] [DecidableEq n], Arm K n → Prop

def ArmClass.Le (P Q : ArmClass) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {i : RootI K}
    {n : Type} [Fintype n] [DecidableEq n] {A : Arm K n},
    P.mem i A → Q.mem i A

variable [NumberField K]

/-- Each loop action is obtained from a primitive action by repetition.
Phrasing the assemblage condition this way hides the construction tree. -/
def Arm.Lifted (A : Arm K n) (P : ArmClass) (i : RootI K) : Prop :=
  ∀ ⦃v g⦄, g ∈ A.loop v →
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d)
      (B : Arm K d) (_ : P.mem i B) (r : ArmRepeat B A),
      ∃ g' ∈ B.loop v, r.lift g' = g

/-- A primitive complex value captured uniformly: there is a number field
`k ⊆ ℂ` such that whenever the embedding under consideration includes `k`
in its image, some primitive arm has that value in its entry field.
For curves we can work over this single `k`, pulling back the indexing
of comparisons along the field embedding rather than geometrically base-changing. -/
def Generates (P : ArmClass) (z : ℂ) : Prop :=
  ∃ k : IntermediateField ℚ ℂ, NumberField k ∧
    ∀ (K : Type) [Field K] [NumberField K] (i : RootI K) (v : InfinitePlace K)
      (f : k →+* K), (∀ x, i.embedding v (f x) = (x : ℂ)) →
      ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d)
        (A : Arm K d), P.mem i A ∧ z ∈ A.cmp.entryField i v

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Eff_ExternalDefs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Code formats for algorithms

Use Mathlib `Partrec` with its standard `Primcodable` instances:
products and lists over naturals and integers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

attribute [local instance 2000] Effective.realCharZero Effective.algebraicFieldSubsemiring
  Effective.realAlgebraicFieldSubsemiring

open scoped Classical

open Polynomial in
theorem I_mem_qbar : Complex.I ∈ qbar := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · intro h
    simpa using congrArg (eval (0 : ℚ)) h
  · simp

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_RootI
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Archimedean embeddings over ℚ(i)

For a number field K containing a specified square root `i` of -1,
work with embeddings sending it to the standard square root of -1.
Every absolute value above infinity is accounted for.

This file provides notation for the embeddings of K obtained when
composing with embeddings of qbar, to index the archimedean places of
(possibly varying) extensions while leaving them implicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.RootI
open NumberField

lemma I_mem_qbar : Complex.I ∈ qbar :=
  Effective.I_mem_qbar

def QI : qbar := ⟨Complex.I, I_mem_qbar⟩

@[simp] lemma coe_QI : (QI : ℂ) = Complex.I := rfl

/-- Orientation condition on a qbar embedding. -/
def Good (σ : qbar →+* ℂ) : Prop := σ QI = Complex.I

@[simp] lemma good_algebraMap : Good (algebraMap qbar ℂ) := rfl

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  (i : RootI K) (v : InfinitePlace K)

/-- Oriented embedding, valued in qbar. -/
def embedQ : K →+* qbar := qbarEmbeddingEquiv K (i.embedding v)

@[simp] lemma coe_embedQ (x) : (i.embedQ v x : ℂ) = i.embedding v x := rfl

@[simp] lemma embedQ_val : i.embedQ v i.val = QI := Subtype.ext (i.embedding_val v)

/-- The place given by composing the embedding at v with a qbar embedding. -/
def move (σ : qbar →+* ℂ) : InfinitePlace K :=
  .mk (σ.comp (i.embedQ v))

@[simp] lemma move_algebraMap : i.move v (algebraMap qbar ℂ) = v :=
  i.mk_embedding v

lemma embedding_move {σ : qbar →+* ℂ} (h : Good σ) :
    i.embedding (i.move v σ) = σ.comp (i.embedQ v) :=
  i.embedding_mk _ (by rw [RingHom.comp_apply, embedQ_val]; exact h)

lemma embedding_move_apply {σ : qbar →+* ℂ} (h : Good σ) (x : K) :
    i.embedding (i.move v σ) x = σ (i.embedQ v x) :=
  RingHom.congr_fun (i.embedding_move v h) x

end OAI.NumberTheory.Transcendence.Arith.RootI
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_ArcPrimitives
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arc primitives (paper 6)

Primitive comparisons with the arc property for their loops.
`ArcPrimitivesGenerate` is the target for the geometric source
of these comparisons.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open NumberField Arith Arc Matrix

variable {K : Type} [Field K] [NumberField K]
variable {d : Type} [Fintype d] [DecidableEq d]
variable (i : RootI K) (A : Arm K d) (v : InfinitePlace K)

namespace Arm

def embedded : IntermediateField ℚ ℂ :=
  (i.embedding v).toRatAlgHom.fieldRange

instance instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded : NumberField (embedded i v) :=
  .of_ringEquiv K _ (AlgEquiv.ofInjective _ (i.embedding v).toRatAlgHom.injective).toRingEquiv

def endpoint : Endpoint d where
  period σ := (A.cmp.unit (i.move v (emb σ))).unit
  orient σ n _ := (A.orient_unit v (emb σ) n).unit

def transition (g : GL d ℤ) : Transition d where
  K := embedded i v
  valid σ := RootI.Good (emb σ)
  grade := A.grade
  src := A.endpoint i v
  dst := A.endpoint i v
  delta := 0
  target := g
  moves σ := {g' | g'.val ∈ A.loop (i.move v (emb σ))}

variable (σ : GQ)

instance instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition (g : GL d ℤ) : NumberField (A.transition i v g).K :=
  inferInstanceAs (NumberField (embedded i v))

end Arm

/-- Arms with the arc property. -/
def ArcPrimitives : ArmClass where
  mem i d _ _ A :=
    ∀ {v} {g : GL d ℤ}, g.val ∈ A.loop v → Available (A.transition i v g) False

/-- These suffice, up to extension of the base, to generate the period field. -/
def ArcPrimitivesGenerate : Prop :=
  Curves.periodField ≤ IntermediateField.adjoin qbar {z | Generates ArcPrimitives z}

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Assembly
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assembling comparisons (paper 6)

Given a class of primitive armed comparisons, we form a `CmpFamily` containing
all primitive comparisons, and still small enough to inherit Key via
`KeyFromArm`. Namely we take projections of arbitrary armed comparisons in
which every elementary loop action comes from a primitive factor.

The point is that this relaxed class is already closed under direct sums and
tensor products. The two constructions are similar: loops inherited from each of
two factors independently; their block actions on combined matrices obey
conjugation compatibilities by functoriality. Orbit-span arguments for these
loops reduce to separating the two factors. We package each construction
as a `Join`, to expose and prove the common features once for both.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Matrix NumberField
open scoped Kronecker

variable {K : Type} [Field K]
variable {n m d : Type} [Fintype n] [Fintype m] [Fintype d]
  [DecidableEq n] [DecidableEq m] [DecidableEq d]
variable {a : n → ℕ} {b : m → ℕ} {e : d → ℕ}

namespace ArmRepeat

def refl (A : Arm K n) : ArmRepeat A A where
  lift M := M
  entry i j := Or.inr ⟨i, j, fun _ => rfl⟩
  lift_one := rfl
  lift_mul _ _ := rfl
  lift_injective := id
  lift_tri := id
  lift_cmp _ _ := rfl
  lift_orient _ _ _ _ _ := rfl

def trans {A : Arm K n} {B : Arm K m} {C : Arm K d}
    (r : ArmRepeat A B) (s : ArmRepeat B C) : ArmRepeat A C where
  lift M := s.lift (r.lift M)
  entry i j := by
    rcases s.entry i j with hs|⟨k,l,hs⟩
    · left
      exact fun _ => hs _
    rcases r.entry k l with hr|⟨k',l',hr⟩
    · left
      intro R _ M
      rw [hs, hr, ← hs (1 : Matrix m m R), s.lift_one]
    · exact Or.inr ⟨k', l', fun M => (hs _).trans (hr M)⟩
  lift_one := by simp
  lift_mul _ _ := by rw [r.lift_mul, s.lift_mul]
  lift_injective h := r.lift_injective (s.lift_injective h)
  lift_tri h := s.lift_tri (r.lift_tri h)
  lift_cmp _ _ := by rw [r.lift_cmp, s.lift_cmp]
  lift_orient _ _ _ _ _ := by rw [r.lift_orient, s.lift_orient]

end ArmRepeat

/-! ## Common construction -/

namespace Arm

lemma span_orbits (A : Arm K n) (v : InfinitePlace K) :
    Submodule.span ℤ (orbits (A.loop v) (insert 0 A.units)) = ⊤ := by
  apply top_unique
  rw [← A.span v]
  apply Submodule.span_mono
  rintro _ ⟨l,hl,u,hu,rfl⟩
  exact ⟨l,hl,u,Set.mem_insert_of_mem _ hu,rfl⟩

lemma fixed' (A : Arm K n) {x} (hx : x ∈ insert 0 A.units) (v : InfinitePlace K) :
    A.cmp.mat v *ᵥ (fun i => (x i : ℂ)) = fun i => (x i : ℂ) := by
  rcases hx with rfl|hx
  · simp only [Pi.zero_apply, Int.cast_zero]; exact mulVec_zero _
  exact A.fixed hx v

lemma orient_fixed' (A : Arm K n) {x} (hx : x ∈ insert 0 A.units)
    (v : InfinitePlace K) (σ : qbar →+* ℂ) (t : ℕ) [NeZero t] :
    A.orient v σ t *ᵥ (fun i => (x i : ZMod t)) = fun i => (x i : ZMod t) := by
  rcases hx with rfl|hx
  · simp only [Pi.zero_apply, Int.cast_zero]; exact mulVec_zero _
  exact A.orient_fixed hx v σ t

/-- Simultaneous construction functorial on matrices and vectors.
Additional properties to control graded triangularity, entry complexity,
faithfulness when operating on each factor, and spanning. -/
structure Join (a : n → ℕ) (b : m → ℕ) (e : d → ℕ) where
  mat {R : Type} [CommRing R] : Matrix n n R → Matrix m m R → Matrix d d R
  vec {R : Type} [CommRing R] : (n → R) → (m → R) → (d → R)
  one {R : Type} [CommRing R] : mat (1 : Matrix n n R) 1 = 1
  mul {R : Type} [CommRing R] (M M' : Matrix n n R) (N N' : Matrix m m R) :
    mat (M * M') (N * N') = mat M N * mat M' N'
  mulVec {R : Type} [CommRing R] (M : Matrix n n R) (N : Matrix m m R) (x y) :
    mat M N *ᵥ vec x y = vec (M *ᵥ x) (N *ᵥ y)
  cast_vec {R : Type} [CommRing R] (x y) :
    (fun i => ((vec x y i : ℤ) : R)) = vec (fun i => (x i : R)) (fun i => (y i : R))
  tri {R : Type} [CommRing R] {M : Matrix n n R} {N : Matrix m m R} :
    M.BlockTriangular a → N.BlockTriangular b → (mat M N).BlockTriangular e
  unitri {R : Type} [CommRing R] {M : Matrix n n R} {N : Matrix m m R} :
    M.BlockUnitriangular a → N.BlockUnitriangular b → (mat M N).BlockUnitriangular e
  left : Selector fun M => mat M 1
  right : Selector fun N => mat 1 N
  injL {R : Type} [CommRing R] : Function.Injective fun M : Matrix n n R => mat M 1
  injR {R : Type} [CommRing R] : Function.Injective fun N : Matrix m m R => mat 1 N
  span {X : Set (n → ℤ)} {Y : Set (m → ℤ)} : 0 ∈ X → 0 ∈ Y →
    Submodule.span ℤ X = ⊤ → Submodule.span ℤ Y = ⊤ →
    Submodule.span ℤ (Set.image2 vec X Y) = ⊤

namespace Join
variable (J : Join a b e) {R : Type} [CommRing R]
variable {M : Matrix n n R} {N : Matrix m m R}

def repeatL : Repeat a e where
  lift M := J.mat M 1
  entry := J.left
  lift_one := J.one
  lift_mul _ _ := by rw [← J.mul, one_mul]
  lift_injective h := J.injL h
  lift_tri h := J.unitri h blockUnitriangular_one

def repeatR : Repeat b e where
  lift N := J.mat 1 N
  entry := J.right
  lift_one := J.one
  lift_mul _ _ := by rw [← J.mul, one_mul]
  lift_injective h := J.injR h
  lift_tri h := J.unitri blockUnitriangular_one h

lemma split (M : Matrix n n R) (N : Matrix m m R) :
    J.repeatL.lift M * J.repeatR.lift N = J.mat M N := by
  change J.mat _ _ * J.mat _ _ = _
  rw [← J.mul, mul_one, one_mul]

lemma unit (hM : IsUnit M) (hN : IsUnit N) : IsUnit (J.mat M N) := by
  rw [← J.split]
  exact (J.repeatL.isUnit_lift hM).mul (J.repeatR.isUnit_lift hN)

lemma inv (hM : IsUnit M) (hN : IsUnit N) :
    (J.mat M N)⁻¹ = J.mat M⁻¹ N⁻¹ := by
  let := hM.invertible
  let := hN.invertible
  apply inv_eq_right_inv
  rw [← J.mul, mul_inv_of_invertible, mul_inv_of_invertible, J.one]

variable {J}

lemma repeat_orbits
    {L : Set (Matrix n n ℤ)} {R : Set (Matrix m m ℤ)}
    {X : Set (n → ℤ)} {Y : Set (m → ℤ)} :
    Set.image2 J.vec (orbits L X) (orbits R Y) ⊆
      orbits (J.repeatL.lift '' L ∪ J.repeatR.lift '' R) (Set.image2 J.vec X Y) := by
  rintro _ ⟨_,⟨l,hl,x,hx,rfl⟩,_,⟨r,hr,y,hy,rfl⟩,rfl⟩
  refine ⟨l.map J.repeatL.liftHom ++ r.map J.repeatR.liftHom,
    ?_, J.vec x y, ⟨x,hx,y,hy,rfl⟩, ?_⟩
  · simp only [List.mem_append, List.mem_map]
    rintro _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · exact Or.inl ⟨_, hl g hg, rfl⟩
    · exact Or.inr ⟨_, hr g hg, rfl⟩
  rw [List.prod_append, ← map_list_prod, ← map_list_prod]
  change (J.repeatL.lift _ * J.repeatR.lift _) *ᵥ _ = _
  rw [J.split, J.mulVec]

variable (A : Arm K n) (B : Arm K m) (J : Join A.grade B.grade e)

/-- Apply a join rule to two armed comparisons. -/
def build : Arm K d where
  cmp := .ofUnit (fun v => J.mat (A.cmp.mat v) (B.cmp.mat v))
    fun v => J.unit (A.cmp.unit v) (B.cmp.unit v)
  grade := e
  tri v := J.tri (A.tri v) (B.tri v)
  loop v := J.repeatL.lift '' A.loop v ∪ J.repeatR.lift '' B.loop v
  loop_tri := by
    rintro v _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · exact J.repeatL.lift_tri (A.loop_tri hg)
    · exact J.repeatR.lift_tri (B.loop_tri hg)
  loop_inv := by
    rintro v _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · exact Or.inl ⟨_, A.loop_inv hg, J.repeatL.lift_inv (A.loop_tri hg).isUnit⟩
    · exact Or.inr ⟨_, B.loop_inv hg, J.repeatR.lift_inv (B.loop_tri hg).isUnit⟩
  orient v σ t _ := J.mat (A.orient v σ t) (B.orient v σ t)
  orient_unit _ _ _ _ := J.unit (A.orient_unit ..) (B.orient_unit ..)
  orient_high _ _ _ := by rw [A.orient_high, B.orient_high, J.one]
  units := Set.image2 J.vec (insert 0 A.units) (insert 0 B.units)
  fixed := by
    rintro _ ⟨x,hx,y,hy,rfl⟩ v
    rw [Comparison.mat_ofUnit, J.cast_vec, J.mulVec, A.fixed' hx, B.fixed' hy]
  orient_fixed := by
    rintro _ ⟨x,hx,y,hy,rfl⟩ v σ t _
    rw [J.cast_vec, J.mulVec, A.orient_fixed' hx, B.orient_fixed' hy]
  span v := by
    apply top_unique
    rw [← J.span (zero_mem_orbits ..) (zero_mem_orbits ..)
      (A.span_orbits v) (B.span_orbits v)]
    exact Submodule.span_mono repeat_orbits

lemma build_cmp (v) :
    (J.build A B).cmp.mat v = J.mat (A.cmp.mat v) (B.cmp.mat v) := rfl

lemma build_orient (v σ t) [NeZero t] :
    (J.build A B).orient v σ t = J.mat (A.orient v σ t) (B.orient v σ t) := rfl

def armL : ArmRepeat A (J.build A B) where
  toRepeat := J.repeatL
  lift_cmp v M := by
    let := (B.cmp.unit v).invertible
    rw [J.build_cmp, J.inv (A.cmp.unit v) (B.cmp.unit v)]
    change J.mat _ 1 = _ * J.mat _ 1 * _
    rw [← J.mul, ← J.mul, mul_one, mul_inv_of_invertible]
  lift_orient v σ t _ M := by
    let := (B.orient_unit v σ t).invertible
    rw [J.build_orient, J.inv (A.orient_unit ..) (B.orient_unit ..)]
    change J.mat _ 1 = _ * J.mat _ 1 * _
    rw [← J.mul, ← J.mul, mul_one, inv_mul_of_invertible]

def armR : ArmRepeat B (J.build A B) where
  toRepeat := J.repeatR
  lift_cmp v M := by
    let := (A.cmp.unit v).invertible
    rw [J.build_cmp, J.inv (A.cmp.unit v) (B.cmp.unit v)]
    change J.mat 1 _ = _ * J.mat 1 _ * _
    rw [← J.mul, ← J.mul, mul_one, mul_inv_of_invertible]
  lift_orient v σ t _ M := by
    let := (A.orient_unit v σ t).invertible
    rw [J.build_orient, J.inv (A.orient_unit ..) (B.orient_unit ..)]
    change J.mat 1 _ = _ * J.mat 1 _ * _
    rw [← J.mul, ← J.mul, mul_one, inv_mul_of_invertible]

variable {A B}

lemma lifted [NumberField K] {P : ArmClass} {i : Arith.RootI K}
    (hA : A.Lifted P i) (hB : B.Lifted P i) :
    (J.build A B).Lifted P i := by
  rintro v _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
  · obtain ⟨d,fd,dd,C,hC,r,x,hx,rfl⟩ := hA hg
    exact ⟨d,fd,dd,C,hC,r.trans (J.armL A B),x,hx,rfl⟩
  · obtain ⟨d,fd,dd,C,hC,r,x,hx,rfl⟩ := hB hg
    exact ⟨d,fd,dd,C,hC,r.trans (J.armR A B),x,hx,rfl⟩

end Join

/-! ## Direct sums -/

open Groups

variable (a b) in
def sum : Join a b (Sum.elim a b) where
  mat M N := fromBlocks M 0 0 N
  vec := Sum.elim
  one := fromBlocks_one
  mul _ _ _ _ := by simp [fromBlocks_multiply]
  mulVec := fromBlocks_mulVec_sumElim_diag
  cast_vec _ _ := by ext (_|_) <;> rfl
  tri h k := by
    rintro (i|i) (j|j) hij
    · exact h hij
    · rfl
    · rfl
    · exact k hij
  unitri := BlockUnitriangular.fromBlocks
  left := by
    rintro (i|i) (j|j)
    · exact Or.inr ⟨i,j,fun _ => rfl⟩
    all_goals left; intros; simp [one_apply]
  right := by
    rintro (i|i) (j|j)
    · left; intros; simp [one_apply]
    · left; intros; simp
    · left; intros; simp
    · exact Or.inr ⟨i,j,fun _ => rfl⟩
  injL h := (fromBlocks_inj.mp h).1
  injR h := (fromBlocks_inj.mp h).2.2.2
  span {X Y} hX hY sx sy := by
    apply top_unique
    let T := (vecSumEquiv n m ℤ).toLinearMap
    have h : T '' (X ×ˢ Y) ⊆ Set.image2 Sum.elim X Y := by
      rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩
    apply le_trans _ (Submodule.span_mono h)
    rw [← Submodule.map_span, Submodule.span_prod_eq _ hX hY, sx, sy]
    simp [T]

/-! ## Tensor products -/

variable (a b) in
def prod [Nonempty n] [Nonempty m] :
    Join a b (fun i : n × m => a i.1 + b i.2) where
  mat M N := M ⊗ₖ N
  vec x y := vecTensor x y
  one := one_kronecker_one
  mul := mul_kronecker_mul
  mulVec := kronecker_mulVec_vecTensor
  cast_vec _ _ := funext fun _ => Int.cast_mul ..
  tri h k := by
    intro i j hij
    by_contra hn
    have h₁ : a i.1 ≤ a j.1 := le_of_not_gt fun g => left_ne_zero_of_mul hn (h g)
    have h₂ : b i.2 ≤ b j.2 := le_of_not_gt fun g => right_ne_zero_of_mul hn (k g)
    exact hij.not_ge (add_le_add h₁ h₂)
  unitri h k := (h.kronecker k).mono (fun _ _ hij => strict_add hij)
  left := by
    intro i j
    by_cases h : i.2 = j.2
    · right
      exact ⟨i.1, j.1, by intros; simp [kroneckerMap_apply, one_apply, ite_eq_left h]⟩
    left
    intros
    have : i ≠ j := fun g => h (congrArg _ g)
    simp [kroneckerMap_apply, one_apply, h, this]
  right := by
    intro i j
    by_cases h : i.1 = j.1
    · right
      exact ⟨i.2, j.2, by intros; simp [kroneckerMap_apply, one_apply, ite_eq_left h]⟩
    left
    intros
    have : i ≠ j := fun g => h (congrArg _ g)
    simp [kroneckerMap_apply, one_apply, h, this]
  injL h := by
    obtain ⟨k⟩ := ‹Nonempty m›
    ext i j
    simpa [kroneckerMap_apply] using congrArg (fun M => M (i,k) (j,k)) h
  injR h := by
    obtain ⟨k⟩ := ‹Nonempty n›
    ext i j
    simpa [kroneckerMap_apply] using congrArg (fun M => M (k,i) (k,j)) h
  span _ _ sx sy := by
    rw [← Submodule.map₂_span_span, sx, sy]
    apply top_unique
    intro v hv; clear hv
    induction v using vecTensor_induction with
    | tmul _ _ => exact Submodule.apply_mem_map₂ _ trivial trivial
    | add _ _ hu hv => exact Submodule.add_mem _ hu hv

/-! ## The family -/

variable (K n) in
def trivialArm : Arm K n where
  cmp := 1
  grade := 0
  tri _ := by intro i j h; exact (lt_irrefl _ h).elim
  loop _ := ∅
  loop_tri h := h.elim
  loop_inv h := h.elim
  orient _ _ _ _ := 1
  orient_unit _ _ _ _ := isUnit_one
  orient_high _ _ _ := rfl
  units := Set.univ
  fixed _ _ := by simp
  orient_fixed _ _ _ _ _ := one_mulVec _
  span _ := by
    apply top_unique
    intro x _
    exact Submodule.subset_span ⟨[], by simp, x, trivial, by simp⟩

end Arm

namespace ArmClass

open Arith

variable [NumberField K] (P : ArmClass) (i : RootI K)
variable {n m : Type} [Fintype n] [Fintype m]

/-- Comparisons that are projections of assembled arms. -/
def Assembled (cmp : Comparison K n) : Prop :=
  ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (A : Arm K d),
    A.Lifted P i ∧ Nonempty (Projection A.cmp cmp)

variable {P i} {x : Comparison K n} {y : Comparison K m}

lemma Assembled.of_lifted [DecidableEq n] {A : Arm K n} (h : A.Lifted P i) :
    P.Assembled i A.cmp :=
  ⟨n, _, _, A, h, ⟨.refl _⟩⟩

lemma Assembled.one : P.Assembled i (1 : Comparison K n) := by
  classical
  exact .of_lifted (A := Arm.trivialArm K n) (fun _ _ h => False.elim h)

lemma Assembled.quot (hx : P.Assembled i x) (p : Projection x y) : P.Assembled i y := by
  obtain ⟨d,fd,dd,A,hA,⟨q⟩⟩ := hx
  exact ⟨d,fd,dd,A,hA,⟨q.trans p⟩⟩

lemma Assembled.sum (hx : P.Assembled i x) (hy : P.Assembled i y) :
    P.Assembled i (x.sum y) := by
  obtain ⟨d,fd,dd,A,hA,⟨p⟩⟩ := hx
  obtain ⟨f,ff,df,B,hB,⟨q⟩⟩ := hy
  have h : P.Assembled i (A.cmp.sum B.cmp) :=
    .of_lifted ((Arm.sum ..).lifted hA hB)
  exact h.quot (p.sum q)

lemma Assembled.prod (hx : P.Assembled i x) (hy : P.Assembled i y) :
    P.Assembled i (x.prod y) := by
  obtain ⟨d,fd,dd,A,hA,⟨p⟩⟩ := hx
  obtain ⟨f,ff,df,B,hB,⟨q⟩⟩ := hy
  suffices h : P.Assembled i (A.cmp.prod B.cmp) from h.quot (p.prod q)
  rcases isEmpty_or_nonempty (d × f) with hemp|⟨a,b⟩
  · have : A.cmp.prod B.cmp = 1 := Comparison.ext _ _ (fun _ => Subsingleton.elim ..)
    rw [this]
    exact .one
  · have : Nonempty d := ⟨a⟩
    have : Nonempty f := ⟨b⟩
    exact .of_lifted ((Arm.prod ..).lifted hA hB)

variable (P i) in
/-- The comparison family associated to a primitive class; closed under sums,
products and projections as required. -/
def family : CmpFamily K where
  mem := P.Assembled i
  one := .one
  sum := Assembled.sum
  prod := Assembled.prod
  quot p h := h.quot p

end ArmClass
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Path
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arms from path frames

This proves that arms with the arc property suffice as primitives
for sharp approximation. Take loop frames on a cover (the loop capture
theorem says this suffices); allow a larger number field for indexing
the comparisons. Weak approximation for this field lets us realize
the transitions for all the required embeddings.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith

lemma Arith.RootI.denseRange_embedding_pi {K : Type*} [Field K] [NumberField K] (i : RootI K) :
    DenseRange (fun x v => i.embedding v x) := by
  let e (v : InfinitePlace K) := (Place.inf v).completionEquiv.symm.trans (i.equiv v)
  have h := Approximation.Weak.HodgeWeakApproximation.weak_approximation K
    (fun v : InfinitePlace K => (Place.inf v).abv) (fun v => (Place.inf v).isNontrivial)
    (fun v w hne h => hne (Place.inf.inj (((Place.inf v).isEquiv_iff_eq (Place.inf w)).mp h)))
  have hs : Function.Surjective (fun x : ∀ v : InfinitePlace K, (Place.inf v).abv.Completion =>
      fun v => e v (x v)) :=
    fun z => ⟨fun v => (e v).symm (z v), funext fun _ => RingEquiv.apply_symm_apply ..⟩
  have he (v : InfinitePlace K) : Isometry (e v) :=
    (i.isometry_equiv v).comp (Isometry.of_dist_eq fun _ _ => rfl)
  exact hs.denseRange.comp h (continuous_pi fun v => (he v).continuous.comp (continuous_apply v))

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Boost_Approx
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic deformation interface

Paper 6 bridge-to-boost interface. Arrays (tensor coordinates) are here treated simply
as families of polynomials. The high prediction `D` and low models `X` are in *base*
coordinates, i.e. after the respective changes of variables to the common base.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {I τ V : Type*}

/--
An arithmetic family `H` with controlled height, close in the chosen inclusion to `D`
and close, through each `σ` and low view `t`, to some member of the indicated model class.
Heights use one simultaneous algebraic denominator `d` (log-budgets for it and for
the archimedean sizes of the family, separately).
-/
structure ArithApprox (views : (qbar →+* ℂ) → τ → Prop)
    (model : τ → (I → MvPolynomial V ℂ) → Prop)
    (height precision : ℝ) (D : I → MvPolynomial V ℂ)
    (d : qbar) (H : I → MvPolynomial V qbar) : Prop where
  ne : d ≠ 0
  integral_den : IsIntegral ℤ d
  house_den : ∀ σ : qbar →+* ℂ, ‖σ d‖ ≤ Real.exp height
  integral : ∀ i a, IsIntegral ℤ (d * coeff a (H i))
  house : ∀ (σ : qbar →+* ℂ) i, ‖map σ (H i)‖ ≤ Real.exp height
  high : ∀ i, ‖map (algebraMap qbar ℂ) (H i) - D i‖ ≤ Real.exp (-precision)
  low : ∀ σ t, views σ t → ∃ X, model t X ∧
    ∀ i, ‖map σ (H i) - X i‖ ≤ Real.exp (-precision)

/--
`T` occurs at zero in a polynomial deformation whose values on the unit circle have
arithmetic approximations.
-/
def Deform (views : (qbar →+* ℂ) → τ → Prop) (model : τ → (I → MvPolynomial V ℂ) → Prop)
    (height precision : ℝ) (T : I → MvPolynomial V ℂ) : Prop :=
  ∃ D : I → Polynomial (MvPolynomial V ℂ), (∀ i, (D i).eval 0 = T i) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∃ d H,
      ArithApprox views model height precision (fun i => (D i).eval (C z)) d H

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Pace
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pace of asymptotics in the Sharp proof

Parameters from §i7 'Scales and order of limits' of Paper 6. The asymptotics
are for `L` tending to infinity, then along the `fast L` filter of compatible
data, called Paces. This just takes sample scales increasing sufficiently
fast (but not according to any particular formula), and requires divisibility
to avoid rounding lengths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Pace

namespace Pace
open Filter

variable {L : ℕ} (p : Pace L)

theorem D_pos (i : Samples L) : 0 < p.D i :=
  (pow_pos p.T_pos _).trans_le (p.D_lb i)

end Pace

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Boost_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Booster interface

One-step arithmetic amplification for the Key Lemma of paper 6. This
replaces the Boost Lemma (lem:boost) with a dual transfer of *nonvanishing*
against a small integral probe.

We use probes on tensor powers and their coefficients in directions,
`splitDot f j A E`. Counting the number of "bad seeds" in the Boost Lemma is
replaced by keeping track of the order `j`. The conclusion of an amplification
step is a *single* descendant retaining nonvanishing, with the same
(unselected exponents and block-)grade, biased distribution, and controlled
order increase. There is no branching count or real error term.

An input for this form of boosting is the bridge deformation property
of the tensors; it is abstracted as the hypothesis `hdeform` below.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}

/-- A low view uses the given archimedean place of the distinguished
copy of `K`, and may label any marked weight system. -/
def KeyData.views (D : KeyData i cmp S) (σ : qbar →+* ℂ)
    (t : InfinitePlace K × S) : Prop :=
  RootI.Good σ ∧ t.1 = i.move D.star σ

namespace Boost

open Filter MvPolynomial Pace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ}

/-- Small polynomial parametrization over ℤ. -/
structure SmallFamily (p : Pace L) {I Param : Type}
    (A : I → MvPolynomial Param (MvPolynomial (Vars L) ℂ)) : Prop where
  norm z : ‖A z‖ ≤ exp (budget p)
  integer z : A z ∈ coeffsSubring _ (coeffsSubring _ ⊥)

/-- One-step dual boosting property. -/
structure Works (D : KeyData i cmp S) (hi lo : ℕ) (p : Pace L) : Prop where
  boost (e : n ↪ Lane L)
    {I : Type} [Fintype I] {k : ℕ} {f : (Fin k → I) → ℤ}
    (hf : SmallProbe p f)
    {Param : Type} {A E : I → MvPolynomial Param (MvPolynomial (Vars L) ℂ)}
    (hA : SmallFamily p A) (hE : SmallFamily p E)
    (model : InfinitePlace K × S → (I → MvPolynomial (Vars L) ℂ) → Prop)
    (hdeform : ∀ q : Param → qbar, (∀ a, IsOfFinOrder (q a)) →
      Deform D.views model (height p) (precision p)
        (fun z => pump e (fun _ => D.High hi) (eval (fun a => C (q a : ℂ)) (A z))))
    {j : ℕ} {β : Vars L →₀ ℕ}
    (hmin : lam L ^ 2 * k * p.N ≤ blockMass e p.w β)
    (hmax : ∑ l, laneMass p.w β l ≤ (m L : ℝ)^2 * k * p.N)
    (hne : ∃ a, coeff β (coeff a (splitDot f j A E)) ≠ 0) :
    ∃ t X E' j' β',
      model t (fun z => pump e (fun _ => D.Low lo t) (X z)) ∧
      coeff β' (splitDot f j' X E') ≠ 0 ∧
      (j' : ℝ) ≤ j + k / (m L : ℝ) ∧
      SameGrade e β β' ∧
      charge e p.w (D.wt t.2) β' ≤ D.κ / 2 * blockMass e p.w β

class Results : Prop where
  works {K : Type} [Field K] [NumberField K] {i : RootI K}
    {n : Type} [Fintype n] [DecidableEq n]
    {cmp : Comparison K n} {S : Marks K}
    (D : KeyData i cmp S) {hi lo : ℕ} (hhi : 0 < hi) (hlo : 0 < lo) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      (∀ j, ∃ X, D.Sample (p.w j) X) → Works D hi lo p

end Boost

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Growth
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pace estimates

Some asymptotics as `L` increases, and as the integer parameters vary in
the fast filter with fixed L. Includes estimates on the seed dimensions,
degree allowances, etc. where divisibility removes rounding errors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open Filter Topology Asymptotics

/-! ## Rounding and growth -/

namespace Seed

open Pace
variable {L : ℕ} (p : Pace L)

theorem D_le_Dplus (i) : p.D i ≤ Dplus p i := Nat.le_add_right ..

theorem Dplus_pos (i) : 0 < Dplus p i := (p.D_pos i).trans_le (D_le_Dplus ..)

/-! ## Seed dimensions -/

/-! ## Heights -/

end Seed
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Boost_Stage
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A stage of propagation by the product formula

The arithmetic heart of dual boosting. We pass from an integral
polynomial detected by a high jet to a conjugate with a not-too-small
low-view coefficient whose charge is favorable. See `Stage.propagate`. Also prepare
such stages and budgets asymptotically via the jet estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open NumberField OAI.NumberTheory.Transcendence.Arith MvPolynomial Pace
open Real (exp)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}

/-- Integral transition to rational finite-test coordinates, viewed
as a matrix from base variables to variables in the finite-test chart.
A scalar is allowed to clear denominators. -/
structure FinAdj (D : KeyData i cmp S) (lo : ℕ) (R : ℝ)
    (p : S.finite) (J : Matrix n n K) (c : K) : Prop where
  integral j k : IsIntegral ℤ (J j k)
  cancels : J * (c • D.finiteTest p) = 1
  scale : p.val.abv c ≤ exp R
  compat v : RespectsWeight (D.wt (S.fin p))
    (D.Low lo (v, S.fin p) * J.map (i.embedding v))
  bound v j k : ‖(D.Low lo (v, S.fin p) * J.map (i.embedding v)) j k‖ ≤ exp R

structure Bounds (D : KeyData i cmp S) (hi lo : ℕ) (R : ℝ) : Prop where
  lo_pos : 0 < lo
  one_le : 1 ≤ R
  kappa : D.κ ≤ R
  card : (Fintype.card n : ℝ) ≤ R
  big : D.A ≤ R / 2
  abswt u j : |D.wt u j| ≤ R / 2
  high j : ∑ k, ‖D.High hi j k‖ ≤ exp R
  low t j k : ‖(D.Low lo t)⁻¹ j k‖ ≤ exp R
  finite (p : S.finite) : ∃ J c, FinAdj D lo R p J c

variable {D : KeyData i cmp S} {hi lo : ℕ} {R : ℝ} {L : ℕ}

/--
A stage at which the high jet is located: `d` is its exponent, `G`
the total weighted mass in the block. Ordinary degree is negligible there.
-/
structure Stage (D : KeyData i cmp S) (hi lo : ℕ) (R : ℝ) (p : Pace L)
    (X : Samples L → Matrix n n K) (e : n ↪ Lane L)
    (d : Vars L →₀ ℕ) (G : ℝ) : Prop extends Bounds D hi lo R where
  sample j : D.Sample (p.w j) (X j)
  mass : blockMass e p.w d = G
  pos : 0 < G
  deg : R * d.degree ≤ D.κ / 64 * G
  last : R * laneMass p.w d (e D.k) ≤ D.κ / 16 * G

variable {p : Pace L} {X : Samples L → Matrix n n K} {e : n ↪ Lane L}
  {d : Vars L →₀ ℕ} {G : ℝ}

/-! ## Preparing stages -/

open Filter

/-- Budgets for a step. -/
structure Active (D : KeyData i cmp S) (hi lo : ℕ) (R : ℝ) (p : Pace L)
    (X : Samples L → Matrix n n K) (e : n ↪ Lane L)
    (d : Vars L →₀ ℕ) (G : ℝ) (k : ℕ) : Prop extends Stage D hi lo R p X e d G where
  budget_one : 1 ≤ budget p
  budget_le : budget p ≤ height p
  vars : (Fintype.card (Vars L) : ℝ) ≤ height p
  small : height p * k ≤ D.κ / 64 * G
  saving : 100 * R * G < precision p * (k / (2 * (m L : ℝ)))

structure Ready (D : KeyData i cmp S) (hi lo : ℕ) (p : Pace L)
    (X : Samples L → Matrix n n K) : Prop where
  budget_one : 1 ≤ budget p
  start (e : n ↪ Lane L) {k : ℕ} (hk : 0 < k) {β : Vars L →₀ ℕ}
    (hmin : lam L ^ 2 * k * p.N ≤ blockMass e p.w β)
    (hmax : ∑ l, laneMass p.w β l ≤ (m L : ℝ)^2 * k * p.N)
    (f : MvPolynomial (Vars L) ℂ) (hne : coeff β f ≠ 0)
    (hint : f ∈ coeffsSubring _ ⊥)
    (hb : ‖f‖ ≤ exp (4 * budget p * k)) :
    ∃ R d G, Active D hi lo R p X e d G k ∧ SameGrade e β d ∧
      exp (-R * G) ≤ ‖coeff d (pump e (fun j => D.HighX hi (X j)) f)‖

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Clock
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint clock spaces and operator filtration

Paper 6 §i15 (algebra) and §i16 (space for one active slot), with
**dual scalar clocks**. Scalar registers are now ordinary polynomials:
offsets translate the variables instead of multiplying by exponentials.
This turns all the gauges needed during exchange into affine substitutions,
which preserve a joint downward-closed finite mask (`Clock`).

We also replace explicit Weyl/shadow calculus with a finite matrix
filtration (`Filtered`). It has two types of conditions:

* limited degree rise, for joint and scalar degrees;
* limited degree drop **at every translated origin**, for flags consisting
  of a scalar variable and the slow variables in the same sample slice.

The former lets us budget space without boundary/truncation errors.
The latter will make it easy to conjugate filtered operators by gauges,
compose them, and re-express them via limited-order divided derivatives.

Here are standalone definitions and basic lemmas; in particular these
definitions are independent of estimates/parameters for their use in the
loop construction and arithmetic bridge.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Clock

variable {I C Y : Type}

/-! ## Degree functions -/

/-! ## Indices -/

variable (k : Clock I C Y)

variable {k}

namespace Idx

theorem scalar_le (d : k.Idx) (i : I) (c : C) : d.val (.inl c, i) ≤ k.scalar i :=
  d.mem i (some c)

variable [Fintype I] [Fintype C] [Fintype Y]

def toMon (k : Clock I C Y) : k.Idx ↪ PolyAction.Mon (Alphabet I C Y) k.order :=
  ⟨fun d ↦ ⟨d.val, d.degree_le⟩, fun _ _ h ↦ val_injective (congrArg PolyAction.Mon.val h)⟩

instance instFintype : Fintype k.Idx :=
  Fintype.ofInjective _ (toMon k).injective

end Idx

/-! ## Affine substitutions -/

variable {R S : Type*}

section
variable [CommSemiring R]

open scoped Matrix

variable [Fintype I] [Fintype C] [Fintype Y]

variable (k)

/-- Affine substitution on ordinary monomials. It suffices to truncate to
the mask, since the mask is invariant when the linear part is upper.
These matrices are transposed relative to `PolyAction.subMat`: they act
on coefficient columns (so multiply in reverse order). -/
def aff (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v : Alphabet I C Y → R) : Matrix k.Idx k.Idx R :=
  (PolyAction.subMat Idx.val Idx.val (PolyAction.affine M v)).transpose

open Classical in
def shift (v : Alphabet I C Y → R) : Matrix k.Idx k.Idx R := k.aff 1 v

end

end Clock

/-! ## Matrix support relations -/

/-! ## Operator filtration -/

namespace Clock

variable {I C Y : Type} {k k' k'' : Clock I C Y} {R : Type*}

variable {q r : I → ℕ}

variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R]

/-- Operator filtration. -/
structure Filtered (q : I → ℕ) (M : Matrix k'.Idx k.Idx R) : Prop where
  rise : Routed RiseRel M
  drop (u : Alphabet I C Y → R) :
    Routed (DropRel q) (k'.shift u * M * k.shift (-u))

end Clock
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Exchange
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exchange interface

Counterpart of paper 6 §i16. The central specification here is
`AdmitsSwap`, for one high and a family of low charts (constant
matrices, repeated across the samples). All its high and low models
are given **in base coordinates** as are all norms and errors.

Exchange acts on

* the active clock mask,
* a **slot**: (payload, buffer) × (coarse, carrier).

The position at which to take a gauge consists only of payload and
coarse coordinates. Exchange is to swap payload with carrier at high,
in the gauge frame and up to small faults. A displacement of payload
afterwards can give a desired scalar translation at high, while at low
the same displacement gives *some* affordable scalar translation.

We thus allow nonzero moves even at low. In return the low model for
the exchange itself can be cleaner: in the gauge frame just a filtered
operator (blockwise on the clocks), plus thin rank loss.
-/

section
noncomputable section

set_option maxSynthPendingDepth 4

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- Abstract interface of the gauges used in the high and low charts. -/
structure Clock.Gauge (I C Y : Type) (R : Type*)
    [Fintype I] [Fintype C] [Fintype Y]
    [DecidableEq I] [DecidableEq C] [DecidableEq Y] [CommRing R] where
  g : (k : Clock I C Y) → Matrix k.Idx k.Idx R
  back : (k : Clock I C Y) → Matrix k.Idx k.Idx R
  g_back k : g k * back k = 1
  back_g k : back k * g k = 1
  comm_shift k {v : Clock.Alphabet I C Y → R} (hv : ∀ y i, v (.inr y, i) = 0) :
    g k * k.shift v = k.shift v * g k
  conj {a b : Clock I C Y} {q : I → ℕ} {F : Matrix b.Idx a.Idx R} :
    Clock.Filtered q F → Clock.Filtered q (g b * F * back a)
  back_conj {a b : Clock I C Y} {q : I → ℕ} {F : Matrix b.Idx a.Idx R} :
    Clock.Filtered q F → Clock.Filtered q (back b * F * g a)

namespace Bridge

open Pace Seed

open scoped Kronecker

/-! ## Matrix tools -/

/-! ## Arithmetic gate height -/

section
open MvPolynomial

variable {m n V : Type*} {b b' : ℝ} {d d' : qbar}

/-- Denominator budget. -/
structure Den (b : ℝ) (d : qbar) : Prop where
  ne : d ≠ 0
  integral : IsIntegral ℤ d
  house : ∀ σ : qbar →+* ℂ, ‖σ d‖ ≤ Real.exp b

/-- Subring of polynomials over the algebraic integers. -/
def ints (V : Type*) : Subring (MvPolynomial V qbar) :=
  coeffsSubring V (integralClosure ℤ qbar).toSubring

def Clears (d : qbar) (A : Matrix m n (MvPolynomial V qbar)) : Prop :=
  ∀ i j, C d * A i j ∈ ints V

def House [Fintype m] [Fintype n] (b : ℝ) (A : Matrix m n (MvPolynomial V qbar)) : Prop :=
  ∀ σ : qbar →+* ℂ, ‖A.map (map σ)‖ ≤ Real.exp b

/-- Arithmetic matrix with a known denominator. -/
structure Budget [Fintype m] [Fintype n] (b : ℝ) (d : qbar)
    (A : Matrix m n (MvPolynomial V qbar)) : Prop where
  den : Den b d
  clears : Clears d A
  house : House b A

def GateHeight [Fintype m] [Fintype n] (b : ℝ) (A : Matrix m n (MvPolynomial V qbar)) : Prop :=
  ∃ d, Budget b d A

end

/-! ## Parameters -/

variable {L : ℕ}

abbrev ArithPoly (L : ℕ) := MvPolynomial (Vars L) qbar

abbrev StageGauge (L : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y] :=
  Clock.Gauge (Samples L) (Cells L) Y (Poly L)

section
variable {Y : Type} [Fintype Y] [DecidableEq Y]

structure GaugeBound (p : Pace L) (k : StageClock L Y) (G : StageGauge L Y) : Prop where
  norm_g : ‖G.g k‖ ≤ Real.exp p.light
  norm_back : ‖G.back k‖ ≤ Real.exp p.light
  deg_g : ∀ i j, (G.g k i j).totalDegree ≤ p.N
  deg_back : ∀ i j, (G.back k i j).totalDegree ≤ p.N

end

/-! ## Positions and slot labels -/

namespace Tiles

end Tiles

/-! ## Exchange specification -/

variable {n τ : Type} [Fintype n]

section
variable (t : Tiles) (p : Pace L) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Model conjugated by position gauges on the clocks. -/
def gauged (G : t.Pos → StageGauge L Y)
    (X : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) :
    Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L) :=
  Matrix.blockDiagonal (fun x ↦ (G (t.pos x)).g _) *
  X *
  Matrix.blockDiagonal (fun x ↦ (G (t.pos x)).back _)

def ideal (G : t.Pos → StageGauge L Y) (X : Matrix (t.Slot p) (t.Slot p) ℂ) :
    Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L) :=
  gauged t p G (1 ⊗ₖ X.map MvPolynomial.C)

/-- Moving the position from `x` to `x'` only, with no simultaneous action
on clocks, realizes a scalar translation between gauge frames. -/
def Displaces (G : t.Pos → StageGauge L Y) (x x' : t.Pos)
    (e : n ↪ Lane L) (T : Matrix n n ℂ) {s : ℕ} (z : Jump L s n) : Prop :=
  (G x).g (aMask p Y) = (G x').g (aMask p Y) * (aMask p Y).shift (vector e T z)

variable {t} (e : n ↪ Lane L) (s : ℕ)

/-- Low approximation: a filtered term in a gauge frame, plus rank loss.
No norm bound on either part is needed. -/
def LowExchange (lo : Matrix n n ℂ) (move : Jump L s n → t.Start → t.P)
    (target : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) : Prop :=
  ∃ (G : t.Pos → StageGauge L Y), ∃ F B,
    (∀ z a d, ∃ z' : Jump L (s + 1) n,
      Displaces t p G (t.start a, d) (move z a, d) e lo z') ∧
    (∀ i j, Clock.Filtered (added p) (cut F i j)) ∧
    Factors (Real.exp (-100 * (R L : ℝ)) * Fintype.card (t.GateIdx p Y)) B ∧
    ‖target - (gauged t p G F + B)‖ ≤ gateError p

variable (t Y)

/-- Exchange data and high approximation.

After passing to gauge frames, the high model is the tensor product
of the identity on clocks and a *near*-swap of payload and carrier.
In particular all faults too are localized purely to the slot.
-/
structure Exchange (hi : Matrix n n ℂ) where
  G : t.Pos → StageGauge L Y
  move : Jump L s n → t.Start → t.P
  X : Matrix (t.Slot p) (t.Slot p) ℂ
  gate : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (ArithPoly L)
  boundsA x : GaugeBound p (aMask p Y) (G x)
  boundsC x : GaugeBound p (cMask p Y) (G x)
  score_move z : ∃ c : ℂ, ∀ a, t.score (move z a) = t.score (t.start a) + c
  displaces z a d : Displaces t p G (t.start a, d) (move z a, d) e hi z
  fault : ‖X - t.swapMat p ℂ‖ ≤ Real.exp (-(M p : ℝ))
  height : GateHeight (gateBudget p) gate
  high : ‖gate.map (MvPolynomial.map (algebraMap qbar ℂ)) - ideal t p G X‖ ≤ gateError p

variable {t p Y e s}

def Exchange.Low {hi : Matrix n n ℂ} (E : Exchange t p Y e s hi)
    (views : (qbar →+* ℂ) → τ → Prop) (lo : τ → Matrix n n ℂ) : Prop :=
  ∀ σ v, views σ v →
    LowExchange p e s (lo v) E.move (E.gate.map (MvPolynomial.map σ))

end

open Filter

/-- Availability of exchanges at all necessary stages and boosts.
Tiles depend only on the slow asymptotic parameter and stage. -/
def AdmitsSwap (Y : Type) [Fintype Y] [DecidableEq Y]
    (views : (qbar →+* ℂ) → τ → Prop) (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  ∀ᶠ L in atTop, ∀ s < depth L,
    ∃ t : Tiles, t.Good L ∧
      ∀ᶠ p in fast L, ∀ e : n ↪ Lane L,
        ∃ E : Exchange t p Y e s hi, E.Low views lo

end Bridge
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Affine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine substitutions on joint clocks and operator filtration

Upper affine substitutions preserve all masks. Their conjugation
action—also for rectangular operators—preserves the filtration, since
for any chosen origin we may change the origin on the other side of the
substitution and just need the support of a linear substitution.

Thus we get gauges. We also give basic operation and base-change lemmas.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Clock

open PolyAction MvPolynomial
open scoped Matrix

variable {I C Y : Type} {R S : Type*}

section
variable [CommSemiring R]
variable {M N : Matrix (Alphabet I C Y) (Alphabet I C Y) R}

variable [Fintype I] [Fintype C] [Fintype Y] (k : Clock I C Y)

variable [DecidableEq I] [DecidableEq C] [DecidableEq Y]

@[simp] theorem aff_one : k.aff (R := R) 1 0 = 1 := by
  rw [aff, affine_one, subMat_X _ Idx.val_injective, Matrix.transpose_one]

end

/-! ## Recentering, products, base change -/

/-! ## Gauge conjugation -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Clock
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Joint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint clocks on the bend

On the high side of the bridge we must implement a given choice
of scalar and slow-clock operator. We pack both into a joint clock,
forming the desired operator by a Weyl term after translation.

At low, resulting joint operators between particular gauge frames
must be realizable using a resource: the **next** scalar seed,
and some slow-clock space (only slightly larger than the original).
The linear condition `Covered` will let us check such realizability.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Clock Filter MvPolynomial

/-! ## Packing clocks -/

variable {L : ℕ}

section
variable (p : Pace L) (Y : Type)

abbrev K₀ := (aMask p Y).Idx
abbrev K₁ := (cMask p Y).Idx
abbrev Alpha (L : ℕ) (Y : Type) := Alphabet (Samples L) (Cells L) Y
abbrev S₀ := (scalarShape p 0).A
abbrev S₁ := (scalarShape p 0).C
abbrev Env [Fintype Y] := (i : Samples L) → Simplex Y ((cMask p Y).total i)
end

variable {p : Pace L} {Y : Type}

def s₀ (k : K₀ p Y) : S₀ p :=
  fun c i ↦ ⟨_, (k.scalar_le i c).trans_lt (Nat.sub_lt (p.D_pos i) Nat.one_pos)⟩

def s₁ (k : K₁ p Y) : S₁ p :=
  fun c i ↦ ⟨_, (k.scalar_le i c).trans_lt (Nat.sub_lt (Dplus_pos p i) Nat.one_pos)⟩

section
variable [Fintype Y]

theorem slow_le {A : StageClock L Y} (k : A.Idx) (i) :
    ∑ y, k.val (.inr y, i) ≤ A.total i := by
  have h := k.total_le i
  rw [totalGrade_eq_sum, Fintype.sum_sum_type] at h
  exact (Nat.le_add_left ..).trans h

def y₀ (k : K₀ p Y) : Env p Y :=
  fun i ↦ ⟨_, (slow_le k i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩

def y₁ (k : K₁ p Y) : Env p Y :=
  fun i ↦ ⟨_, slow_le k i⟩

/-- Assemble a joint monomial. -/
def pack (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) : Alpha L Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | (.inl c, i) => x c i
    | (.inr j, i) => y i j

@[simp] theorem pack_inl (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) (c i) :
    pack x y (.inl c, i) = x c i := rfl

@[simp] theorem pack_inr (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) (j i) :
    pack x y (.inr j, i) = y i j := rfl

end

/-! ## Splitting the translations -/

variable {n : Type} {s : ℕ}

variable [Fintype n]

/-! ## Bend orders -/

variable [Fintype Y]

variable (e : n ↪ Lane L) (T : Matrix n n ℂ)

/-- Pumped scalar seed. -/
def raw (p : Pace L) (s : ℕ) (e : n ↪ Lane L) (T : Matrix n n ℂ) :=
  pump e (fun _ ↦ T) ∘ scalar p s

/-! ## Recovering with the next scalar register -/

/-- Obtainable from the scalar seed in the indicated stage and free
maps indexed by enlarged slow clocks. -/
def Covered (e : n ↪ Lane L) (T : Matrix n n ℂ) (s : ℕ)
    (F : Matrix (K₁ p Y) (K₀ p Y) (Poly L)) : Prop :=
  ∃ u : Env p Y → Env p Y → Key p s → Poly L,
    ∀ k' k, F k' k = ∑ o, u (y₁ k') (y₀ k) o * raw p s e T ((), s₀ k, o, s₁ k')

/-! ## Local gauge alignment

We pay a fixed toll for unboosted lanes in any embedded protocol.
After this translation apply a filtered operator, ending the bend on
the output mask. Express this transition `cross` between the gauge
frames selected before and after the move.

At high, the filtered operator is chosen to recover the target
exactly between frames. At low we only need filteredness and obtain
coverage, including the extra operator from low exchange.
-/

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge interface on raw stock

The stock here consists of a single scalar register with one dormant
bundle, not yet restricted and not tensored with other resources.
`BridgeStep` deforms it and requests arithmetic approximations on
the unit circle. For low models of the approximations:

* part of the stock is "cashed in", retaining only a passive resource,
  with a large saving on the price;
* part remains active, realized using the next scalar register and a
  budgeted passive resource.

Everything is stated in base variables. Thus on either side of the
bridge the scalar register must be transformed by its chart.

This is our variant of the Bridge Lemma (§i12, i17–18) adapted to
the dual obstruction approach and our descent organization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Filter Pace Seed Shape

variable {L : ℕ} {n τ : Type} [Fintype n]

section
variable (p : Pace L) (s : ℕ) (Y : Type) [Fintype Y] (b : Bundle)

variable (e : n ↪ Lane L)

def BridgeStep (views : (qbar →+* ℂ) → τ → Prop)
    (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  Boost.Deform views (fun v ↦ LowModel p s Y b e (lo v))
    (lam L ^ 4 * p.N) ((m L : ℝ) ^ 20 * p.N)
    (pump e (fun _ ↦ hi) ∘ stock p s Y b)

end

/-- Bridge steps available throughout the descent. -/
def AdmitsBridge (Y : Type) [Fintype Y] (views : (qbar →+* ℂ) → τ → Prop)
    (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ s < depth L,
    ∃ b : Bundle, b.Small p ∧
      ∀ e : n ↪ Lane L, BridgeStep p s Y b e views hi lo

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Game
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge protocol and its high and low readings

We now combine amplification, exchange, and local clock transitions.

A script calls an exchange gate once in each summand (active track).
After this call, the script follows up with a toll and a joint-clock
operation; movement on the deck in this follow-up must respect
prescribed position moves. A scripted run can be taken over any
polynomial coefficient ring.

Here we describe complex scripts reproducing the desired high-side
deformation up to an amplified fault remnant (when using the high
model of exchange). We also show how any suitably behaved script
composes with a regular low model of exchange for recovery via
the next scalar register.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

/-! ## Script -/

section
variable (t p Y)

abbrev Fore := K₀ p Y × t.Deck p
abbrev Aft := K₁ p Y × t.Deck p
abbrev Call (s : ℕ) := Key p s × (SlowOps p Y × t.Head p × t.Head p)

abbrev Format (s : ℕ) [NeZero (M p)] : Shape :=
  stockShape p s Y (t.bundle p)

/-- Knobs for scripting a run over an arbitrary ring. -/
structure Script (s : ℕ) (P : Type) where
  /-- From the through-wire label, feed tracks. -/
  send : Matrix (t.Tracks L) (t.Code L) P
  /-- Recover that label from tracks. -/
  read : Matrix (t.Code L) (t.Tracks L) P
  /-- Clock operation before entering the exchange. -/
  pre : t.Pos → Matrix (K₀ p Y) (K₀ p Y) P
  /-- Clock operation on exit. -/
  exit : t.Pos → Matrix (K₁ p Y) (K₁ p Y) P
  /-- Movement after exchange. -/
  follow : Rep L → Call t p Y s → Matrix (t.Deck p) (t.Deck p) P
  /-- After follow-up movement, bend the clocks according to
  the destination position and the call. -/
  act : Call t p Y s → t.Pos → Matrix (K₁ p Y) (K₀ p Y) P

end

/-! ## Going into the gauge frames -/

/-! ## High script -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Recovery
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for low-side recovery

Two protocols as tensor restrictions:

* When using a regular low gate, between the gauge frames the whole
  central part of the computation is obtained using the next scalar
  register. We need passive wires in addition; in particular, to let
  the input see its position, a coarse label for the active track
  takes a detour (W–A–B).
* When using a rank loss term, we send even the carrier for this track
  on that detour. Now the gate itself can be executed at the input,
  up to factoring, so this time our A–B wire is thin.

Both price estimates and asymptotics will be handled separately.
Here we check shapes and the tensor algebra.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

open Shape

/-! ## Paying for a sum with broadcast from B -/

@[reducible] noncomputable def ec20782_2128_1_240 :
    (J : Type) → (x221221 : J) → (motive : (b : J) → @Eq J b x221221 → Type) → motive x221221 (@rfl J x221221) → (b : J) → (e : @Eq J b x221221) → motive b e :=
  fun (J : Type) (x221221 : J) ↦ OAI.NumberTheory.Transcendence.Shared.Einstein.recLeft J x221221

theorem ec20782_2128_1_249 :
    ∀ (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), @Eq J x2222 x2222 :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ @Eq.refl J x2222

theorem ec20782_2128_1_262 :
    ∀ (J : Type) (x22121 x221221 : J) {b : Prop}, ec20782_2128_1_246 J x22121 x221221 → b → And (ec20782_2128_1_246 J x22121 x221221) b :=
  fun (J : Type) (x22121 x221221 : J) ↦ @And.intro (ec20782_2128_1_246 J x22121 x221221)

theorem ec20782_2128_1_264 :
    ∀ (J : Type) (x221221 : J) {b : Prop}, ec20782_2128_1_241 J x221221 x221221 → b → And (ec20782_2128_1_241 J x221221 x221221) b :=
  fun (J : Type) (x221221 : J) ↦ @And.intro (ec20782_2128_1_241 J x221221 x221221)

theorem ec20782_2128_1_265 :
    ∀ (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) {b : Prop}, @Eq J x2222 x2222 → b → And (@Eq J x2222 x2222) b :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ @And.intro (@Eq J x2222 x2222)

@[reducible] noncomputable def ec20782_2128_1_268 :
    (J : Type) → J → Prop → Prop :=
  fun (J : Type) (x221221 : J) ↦ And (ec20782_2128_1_241 J x221221 x221221)

theorem ec20782_2128_1_273 :
    ∀ (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), And (@Eq J x2222 x2222) (@Eq J x2222 x2222) :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ @ec20782_2128_1_265 J ec_h1 x2222 (@Eq J x2222 x2222) (ec20782_2128_1_249 J ec_h1 x2222) (ec20782_2128_1_249 J ec_h1 x2222)

theorem ec20782_2128_1_274 :
    ∀ (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) → And (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) ↦ @And.right True (And (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222))) h

theorem ec20782_2128_1_276 :
    ∀ (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) → And (@Eq J x2122 x22121) (@Eq J x221222 x2222) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) ↦ @And.right (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (ec20782_2128_1_274 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)

@[reducible] noncomputable def ec20782_2128_1_291 :
    (J : Type) → J → J → Prop :=
  fun (J : Type) (x22121 : J) ↦ ec20782_2128_1_246 J x22121

@[reducible] noncomputable def ec20782_2128_1_296 :
    (J : Type) → (x221221 : J) → (motive : (b : J) → @Eq J b x221221 → Type) → motive x221221 (@rfl J x221221) → (b : J) → (e : @Eq J b x221221) → motive b e :=
  fun (J : Type) (x221221 : J) ↦ ec20782_2128_1_240 J x221221

@[reducible] noncomputable def ec20782_2128_1_300 :
    (J : Type) → J → Prop → Prop :=
  fun (J : Type) (x221221 : J) ↦ ec20782_2128_1_268 J x221221

theorem ec20782_2128_1_301 :
    ∀ (J : Type) (x221221 : J) {b : Prop}, ec20782_2128_1_241 J x221221 x221221 → b → And (ec20782_2128_1_241 J x221221 x221221) b :=
  fun (J : Type) (x221221 : J) ↦ @ec20782_2128_1_264 J x221221

theorem ec20782_2128_1_308 :
    ∀ (J : Type) (x22121 x221221 : J) {b : Prop}, ec20782_2128_1_246 J x22121 x221221 → b → And (ec20782_2128_1_246 J x22121 x221221) b :=
  fun (J : Type) (x22121 x221221 : J) ↦ @ec20782_2128_1_262 J x22121 x221221

theorem ec20782_2128_1_311 :
    ∀ (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), And (@Eq J x2222 x2222) (@Eq J x2222 x2222) :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_273 J ec_h1 x2222

theorem ec20782_2128_1_313 :
    ∀ (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), @Eq J x2222 x2222 :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_249 J ec_h1 x2222

theorem ec20782_2128_1_326 :
    ∀ (J : Type) (x22121 x221221 x221222 : J), ec20782_2128_1_246 J x22121 x221221 → ec20782_2128_1_246 J x22121 x221222 → And (ec20782_2128_1_246 J x22121 x221221) (ec20782_2128_1_291 J x22121 x221222) :=
  fun (J : Type) (x22121 x221221 x221222 : J) (h : ec20782_2128_1_246 J x22121 x221221) (h_1 : ec20782_2128_1_246 J x22121 x221222) ↦ @ec20782_2128_1_308 J x22121 x221221 (ec20782_2128_1_291 J x22121 x221222) h h_1

@[reducible] noncomputable def ec20782_2128_1_350 :
    (J : Type) → J → J → Prop :=
  fun (J : Type) (x22121 : J) ↦ ec20782_2128_1_291 J x22121

@[reducible] noncomputable def ec20782_2128_1_358 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) ↦ ec20782_2128_1_8 J (ec20782_2128_1_355 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)

@[reducible] noncomputable def ec20782_2128_1_359 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) ↦ @Eq J (ec20782_2128_1_356 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)

@[reducible] noncomputable def ec20782_2128_1_360 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) (_z : Unit) ↦ And (ec20782_2128_1_359 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222 (ec20782_2128_1_357 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)) (ec20782_2128_1_359 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222 (ec20782_2128_1_358 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222))

@[reducible] noncomputable def ec20782_2128_1_361 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_302 X J (ec20782_2128_1_303 X J (ec20782_2128_1_351 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)))) (ec20782_2128_1_357 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_293 X J (ec20782_2128_1_298 X J (ec20782_2128_1_352 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)))) (ec20782_2128_1_356 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)) (@Eq J (ec20782_2128_1_358 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222) (ec20782_2128_1_305 X J (ec20782_2128_1_295 X J (ec20782_2128_1_353 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222))))))

@[reducible] noncomputable def ec20782_2128_1_362 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) → ec20782_2128_1_0 X (Prod J (Prod J J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_294 X J

@[reducible] noncomputable def ec20782_2128_1_363 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) → ec20782_2128_1_10 X (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_298 X J

@[reducible] noncomputable def ec20782_2128_1_364 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_303 X J

@[reducible] noncomputable def ec20782_2128_1_365 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_305 X J

@[reducible] noncomputable def ec20782_2128_1_366 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_304 X J

@[reducible] noncomputable def ec20782_2128_1_367 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (Prod J (Prod J J)) → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_297 X J

@[reducible] noncomputable def ec20782_2128_1_368 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_295 X J

@[reducible] noncomputable def ec20782_2128_1_369 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_299 X J

@[reducible] noncomputable def ec20782_2128_1_370 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) → Prod Unit J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_302 X J

@[reducible] noncomputable def ec20782_2128_1_371 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (Prod Unit J) → Prod Unit J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_293 X J

@[reducible] noncomputable def ec20782_2128_1_372 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_314 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_373 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_307 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_374 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_309 X J ec_h1

theorem ec20782_2128_1_375 :
    ∀ (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), @Eq J x2222 x2222 :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_313 J ec_h1 x2222

theorem ec20782_2128_1_376 :
    ∀ (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), And (@Eq J x2222 x2222) (@Eq J x2222 x2222) :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_311 J ec_h1 x2222

@[reducible] noncomputable def ec20782_2128_1_377 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (fst : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → ec20782_2128_1_90 X J ec_h1 fst → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_310 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_378 :
    (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prop → Prop :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_312 J ec_h1 x2222

@[reducible] noncomputable def ec20782_2128_1_379 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_306 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_380 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) ↦ ec20782_2128_1_316 X J ec_h1 x211

@[reducible] noncomputable def ec20782_2128_1_381 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) ↦ ec20782_2128_1_317 X J ec_h1 x11

@[reducible] noncomputable def ec20782_2128_1_382 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) ↦ ec20782_2128_1_318 X J ec_h1 x2211

@[reducible] noncomputable def ec20782_2128_1_383 :
    (J : Type) → (ec_h1 : Fintype J) → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod J J :=
  fun (J : Type) (ec_h1 : Fintype J) (x221221 : J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_319 J ec_h1 x221221 x2222

@[reducible] noncomputable def ec20782_2128_1_384 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_322 X J ec_h1 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_385 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x221221 : J) ↦ ec20782_2128_1_321 X J ec_h1 x11 x221221

@[reducible] noncomputable def ec20782_2128_1_386 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_324 X J ec_h1 x11 x211 x2211 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_387 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_323 X J ec_h1 x11 x211 x2211 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_389 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) ↦ ec20782_2128_1_385 X J ec_h1 x11 x221221 (ec20782_2128_1_374 X J ec_h1 (ec20782_2128_1_380 X J ec_h1 x211 (ec20782_2128_1_33 J x22121)) (ec20782_2128_1_373 X J ec_h1 (ec20782_2128_1_382 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_383 J ec_h1 x221221 x2222))) (ec20782_2128_1_384 X J ec_h1 x2221 x2222)))

@[reducible] noncomputable def ec20782_2128_1_390 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) ↦ ec20782_2128_1_366 X J (ec20782_2128_1_389 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)

@[reducible] noncomputable def ec20782_2128_1_391 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) ↦ ec20782_2128_1_369 X J (ec20782_2128_1_390 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)

@[reducible] noncomputable def ec20782_2128_1_392 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) ↦ ec20782_2128_1_367 X J (ec20782_2128_1_362 X J (ec20782_2128_1_391 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121))

@[reducible] noncomputable def ec20782_2128_1_393 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) ↦ ec20782_2128_1_41 J (ec20782_2128_1_392 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)

@[reducible] noncomputable def ec20782_2128_1_394 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) ↦ ec20782_2128_1_36 J (ec20782_2128_1_392 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)

@[reducible] noncomputable def ec20782_2128_1_395 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) ↦ @Eq J (ec20782_2128_1_394 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)

@[reducible] noncomputable def ec20782_2128_1_396 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) ↦ ec20782_2128_1_15 J (ec20782_2128_1_393 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)

@[reducible] noncomputable def ec20782_2128_1_397 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) ↦ ec20782_2128_1_8 J (ec20782_2128_1_393 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)

@[reducible] noncomputable def ec20782_2128_1_398 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) (_z : Unit) ↦ And (ec20782_2128_1_395 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121 (ec20782_2128_1_396 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)) (ec20782_2128_1_395 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121 (ec20782_2128_1_397 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121))

@[reducible] noncomputable def ec20782_2128_1_399 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x22121 : J) (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_370 X J (ec20782_2128_1_364 X J (ec20782_2128_1_389 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)))) (ec20782_2128_1_396 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_371 X J (ec20782_2128_1_363 X J (ec20782_2128_1_390 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)))) (ec20782_2128_1_394 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)) (@Eq J (ec20782_2128_1_397 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121) (ec20782_2128_1_365 X J (ec20782_2128_1_368 X J (ec20782_2128_1_391 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121))))))

theorem ec20782_2128_1_400 :
    ∀ (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), And (@Eq J x2222 x2222) (@Eq J x2222 x2222) :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_376 J ec_h1 x2222

@[reducible] noncomputable def ec20782_2128_1_401 :
    (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prop → Prop :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_378 J ec_h1 x2222

@[reducible] noncomputable def ec20782_2128_1_402 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_379 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_403 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_373 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_404 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (fst : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → ec20782_2128_1_90 X J ec_h1 fst → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_377 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_405 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_374 X J ec_h1

theorem ec20782_2128_1_406 :
    ∀ (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)), @Eq J x2222 x2222 :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_375 J ec_h1 x2222

@[reducible] noncomputable def ec20782_2128_1_407 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) ↦ ec20782_2128_1_381 X J ec_h1 x11

@[reducible] noncomputable def ec20782_2128_1_408 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) ↦ ec20782_2128_1_382 X J ec_h1 x2211

@[reducible] noncomputable def ec20782_2128_1_409 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) ↦ ec20782_2128_1_380 X J ec_h1 x211

@[reducible] noncomputable def ec20782_2128_1_410 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_384 X J ec_h1 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_411 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_387 X J ec_h1 x11 x211 x2211 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_412 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_386 X J ec_h1 x11 x211 x2211 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_418 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) ↦ ec20782_2128_1_402 X J ec_h1 (ec20782_2128_1_407 X J ec_h1 x11 (ec20782_2128_1_414 J x221221)) (ec20782_2128_1_405 X J ec_h1 (ec20782_2128_1_409 X J ec_h1 x211 (ec20782_2128_1_414 J x221221)) (ec20782_2128_1_403 X J ec_h1 (ec20782_2128_1_408 X J ec_h1 x2211 (ec20782_2128_1_35 J x221221 (ec20782_2128_1_2 J x221221 x2222))) (ec20782_2128_1_410 X J ec_h1 x2221 x2222)))

@[reducible] noncomputable def ec20782_2128_1_419 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) ↦ ec20782_2128_1_366 X J (ec20782_2128_1_418 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)

@[reducible] noncomputable def ec20782_2128_1_420 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) ↦ ec20782_2128_1_369 X J (ec20782_2128_1_419 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)

@[reducible] noncomputable def ec20782_2128_1_421 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) ↦ ec20782_2128_1_367 X J (ec20782_2128_1_362 X J (ec20782_2128_1_420 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221))

@[reducible] noncomputable def ec20782_2128_1_422 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) ↦ ec20782_2128_1_36 J (ec20782_2128_1_421 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)

@[reducible] noncomputable def ec20782_2128_1_423 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) ↦ ec20782_2128_1_41 J (ec20782_2128_1_421 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)

@[reducible] noncomputable def ec20782_2128_1_424 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) ↦ @Eq J (ec20782_2128_1_422 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)

@[reducible] noncomputable def ec20782_2128_1_425 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) ↦ ec20782_2128_1_8 J (ec20782_2128_1_423 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)

@[reducible] noncomputable def ec20782_2128_1_426 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) ↦ ec20782_2128_1_15 J (ec20782_2128_1_423 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)

@[reducible] noncomputable def ec20782_2128_1_427 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) (_z : Unit) ↦ And (ec20782_2128_1_424 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221 (ec20782_2128_1_426 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)) (ec20782_2128_1_424 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221 (ec20782_2128_1_425 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221))

@[reducible] noncomputable def ec20782_2128_1_428 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221221 : J) (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_370 X J (ec20782_2128_1_364 X J (ec20782_2128_1_418 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)))) (ec20782_2128_1_426 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_371 X J (ec20782_2128_1_363 X J (ec20782_2128_1_419 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)))) (ec20782_2128_1_422 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)) (@Eq J (ec20782_2128_1_425 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221) (ec20782_2128_1_365 X J (ec20782_2128_1_368 X J (ec20782_2128_1_420 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221))))))

@[reducible] noncomputable def ec20782_2128_1_429 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) → (x122 : J) → (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) → (x2122 : J) → (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) → (x22121 x221221 x221222 : J) → (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) → (h : @Eq J x122 x221221) → (h_1 : @Eq J x2122 x22121) → (h_2 : @Eq J x221222 x2222) → (h_3 : ec20782_2128_1_246 J x22121 x221221) → (h_4 : ec20782_2128_1_246 J x22121 x221222) → ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_328 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (@And.intro True (And (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222))) True.intro (@And.intro (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) h (@And.intro (@Eq J x2122 x22121) (@Eq J x221222 x2222) h_1 h_2))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (ec20782_2128_1_326 J x22121 x221221 x221222 h_3 h_4))) Unit.unit))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (h : @Eq J x122 x221221) (h_1 : @Eq J x2122 x22121) (h_2 : @Eq J x221222 x2222) (h_3 : ec20782_2128_1_246 J x22121 x221221) (h_4 : ec20782_2128_1_246 J x22121 x221222) ↦ ec20782_2128_1_296 J x221221 (fun (x122 : J) (h : @Eq J x122 x221221) ↦ ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_328 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (@And.intro True (And (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222))) True.intro (@And.intro (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) h (@And.intro (@Eq J x2122 x22121) (@Eq J x221222 x2222) h_1 h_2))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (ec20782_2128_1_326 J x22121 x221221 x221222 h_3 h_4))) Unit.unit)))) (OAI.NumberTheory.Transcendence.Shared.Einstein.recLeft J x22121 (fun (x2122 : J) (h : @Eq J x2122 x22121) ↦ ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_339 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_349 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_348 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_349 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_349 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122) Unit.unit (@And.intro True (ec20782_2128_1_300 J x221221 (And (@Eq J x2122 x22121) (@Eq J x221222 x2222))) True.intro (@ec20782_2128_1_301 J x221221 (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (ec20782_2128_1_290 J x221221) (@And.intro (@Eq J x2122 x22121) (@Eq J x221222 x2222) h h_2))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_348 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_348 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_348 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122) Unit.unit (ec20782_2128_1_326 J x22121 x221221 x221222 h_3 h_4))) Unit.unit)))) (ec20782_2128_1_315 J ec_h1 x2222 (fun (x221222 : J) (h : @Eq J x221222 x2222) ↦ (h_5 : ec20782_2128_1_350 J x22121 x221222) → ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_351 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_361 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_360 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_361 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_361 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222) Unit.unit (@And.intro True (ec20782_2128_1_300 J x221221 (And (ec20782_2128_1_350 J x22121 x22121) (@Eq J x221222 x2222))) True.intro (@ec20782_2128_1_301 J x221221 (And (ec20782_2128_1_350 J x22121 x22121) (@Eq J x221222 x2222)) (ec20782_2128_1_290 J x221221) (@And.intro (ec20782_2128_1_350 J x22121 x22121) (@Eq J x221222 x2222) (@Eq.refl J x22121) h))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_360 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_360 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_360 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222) Unit.unit (@ec20782_2128_1_308 J x22121 x221221 (ec20782_2128_1_350 J x22121 x221222) h_3 h_5))) Unit.unit)))) (fun (h : ec20782_2128_1_291 J x22121 x2222) ↦ ec20782_2128_1_296 J x221221 (fun (x22121 : J) (h : @Eq J x22121 x221221) ↦ (h_5 : ec20782_2128_1_388 J x22121 x2222) → ec20782_2128_1_372 X J ec_h1 (ec20782_2128_1_377 X J ec_h1 (ec20782_2128_1_389 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_399 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_398 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_399 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_399 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121) Unit.unit (@And.intro True (ec20782_2128_1_300 J x221221 (And (ec20782_2128_1_388 J x22121 x22121) (@Eq J x2222 x2222))) True.intro (@ec20782_2128_1_301 J x221221 (And (ec20782_2128_1_388 J x22121 x22121) (@Eq J x2222 x2222)) (ec20782_2128_1_290 J x221221) (@And.intro (ec20782_2128_1_388 J x22121 x22121) (@Eq J x2222 x2222) (@Eq.refl J x22121) (ec20782_2128_1_375 J ec_h1 x2222)))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_398 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_398 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_398 X J ec_h1 x11 x211 x2211 x221221 x2221 x2222 x22121) Unit.unit (@And.intro (ec20782_2128_1_388 J x22121 x221221) (ec20782_2128_1_388 J x22121 x2222) h h_5))) Unit.unit)))) (fun (h : ec20782_2128_1_241 J x221221 x2222) ↦ ec20782_2128_1_315 J ec_h1 x2222 (fun (x221221 : J) (h : @Eq J x221221 x2222) ↦ ec20782_2128_1_372 X J ec_h1 (ec20782_2128_1_404 X J ec_h1 (ec20782_2128_1_418 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_428 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_427 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_428 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_428 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221) Unit.unit (@And.intro True (ec20782_2128_1_417 J x221221 (ec20782_2128_1_417 J x221221 (@Eq J x2222 x2222))) True.intro (@ec20782_2128_1_416 J x221221 (ec20782_2128_1_417 J x221221 (@Eq J x2222 x2222)) (ec20782_2128_1_413 J x221221) (@ec20782_2128_1_416 J x221221 (@Eq J x2222 x2222) (ec20782_2128_1_413 J x221221) (ec20782_2128_1_406 J ec_h1 x2222)))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_427 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_427 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_427 X J ec_h1 x11 x211 x2211 x2221 x2222 x221221) Unit.unit (@ec20782_2128_1_416 J x221221 (ec20782_2128_1_415 J x221221 x2222) (ec20782_2128_1_413 J x221221) h))) Unit.unit)))) (@ec20782_2128_1_120 X J ec_h1 (ec20782_2128_1_404 X J ec_h1 (ec20782_2128_1_278 X J ec_h1 x11 x211 x2211 x2221 x2222) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_412 X J ec_h1 x11 x211 x2211 x2221 x2222))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_411 X J ec_h1 x11 x211 x2211 x2221 x2222))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_412 X J ec_h1 x11 x211 x2211 x2221 x2222)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_412 X J ec_h1 x11 x211 x2211 x2221 x2222) Unit.unit (@And.intro True (ec20782_2128_1_401 J ec_h1 x2222 (ec20782_2128_1_401 J ec_h1 x2222 (@Eq J x2222 x2222))) True.intro (@ec20782_2128_1_265 J ec_h1 x2222 (ec20782_2128_1_401 J ec_h1 x2222 (@Eq J x2222 x2222)) (ec20782_2128_1_406 J ec_h1 x2222) (ec20782_2128_1_400 J ec_h1 x2222))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_411 X J ec_h1 x11 x211 x2211 x2221 x2222))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_411 X J ec_h1 x11 x211 x2211 x2221 x2222)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_411 X J ec_h1 x11 x211 x2211 x2221 x2222) Unit.unit (ec20782_2128_1_400 J ec_h1 x2222))) Unit.unit))) (ec20782_2128_1_73 X J x2222 (ec20782_2128_1_69 X (ec20782_2128_1_56 X x11 (ec20782_2128_1_52 X x211 (ec20782_2128_1_42 X x2211 x2221))) ec20782_2128_1_83)) fun (rel : @Sigma J (ec20782_2128_1_70 X J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prop) (all : ec20782_2128_1_118 X J ec_h1 rel) ↦ all x2222 x11 x211 x2211 x2221) x221221 h) x22121 h_3 h) x221222 h_2 h_4) x2122 h_1) x122 h

@[reducible] noncomputable def ec20782_2128_1_430 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) → (x122 : J) → (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) → (x2122 : J) → (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) → (x22121 x221221 x221222 : J) → (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) → (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) → (h_1 : @Eq J x2122 x22121) → (h_2 : @Eq J x221222 x2222) → (h_3 : ec20782_2128_1_246 J x22121 x221221) → (h_4 : ec20782_2128_1_246 J x22121 x221222) → ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_328 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (@And.intro True (And (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222))) True.intro (@And.intro (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (@And.left (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (ec20782_2128_1_274 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)) (@And.intro (@Eq J x2122 x22121) (@Eq J x221222 x2222) h_1 h_2))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (ec20782_2128_1_326 J x22121 x221221 x221222 h_3 h_4))) Unit.unit))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) ↦ ec20782_2128_1_429 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 (@And.left (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (ec20782_2128_1_274 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h))

@[reducible] noncomputable def ec20782_2128_1_431 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) → (x122 : J) → (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) → (x2122 : J) → (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) → (x22121 x221221 x221222 : J) → (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) → (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) → (h_1 : @Eq J x221222 x2222) → (h_2 : ec20782_2128_1_246 J x22121 x221221) → (h_3 : ec20782_2128_1_246 J x22121 x221222) → ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_328 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (@And.intro True (And (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222))) True.intro (@And.intro (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (@And.left (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (ec20782_2128_1_274 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)) (@And.intro (@Eq J x2122 x22121) (@Eq J x221222 x2222) (@And.left (@Eq J x2122 x22121) (@Eq J x221222 x2222) (ec20782_2128_1_276 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)) h_1))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (ec20782_2128_1_326 J x22121 x221221 x221222 h_2 h_3))) Unit.unit))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) ↦ ec20782_2128_1_430 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h (@And.left (@Eq J x2122 x22121) (@Eq J x221222 x2222) (ec20782_2128_1_276 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h))

@[reducible] noncomputable def ec20782_2128_1_432 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) → (x122 : J) → (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) → (x2122 : J) → (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) → (x22121 x221221 x221222 : J) → (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) → (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) → (h_1 : ec20782_2128_1_246 J x22121 x221221) → (h_2 : ec20782_2128_1_246 J x22121 x221222) → ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_328 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (@And.intro True (And (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222))) True.intro (@And.intro (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (@And.left (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (ec20782_2128_1_274 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)) (@And.intro (@Eq J x2122 x22121) (@Eq J x221222 x2222) (@And.left (@Eq J x2122 x22121) (@Eq J x221222 x2222) (ec20782_2128_1_276 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)) (@And.right (@Eq J x2122 x22121) (@Eq J x221222 x2222) (ec20782_2128_1_276 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h))))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (ec20782_2128_1_326 J x22121 x221221 x221222 h_1 h_2))) Unit.unit))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) ↦ ec20782_2128_1_431 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h (@And.right (@Eq J x2122 x22121) (@Eq J x221222 x2222) (ec20782_2128_1_276 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h))

@[reducible] noncomputable def ec20782_2128_1_433 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) → (x122 : J) → (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) → (x2122 : J) → (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) → (x22121 x221221 x221222 : J) → (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) → (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) → (h_1 : And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) → (h_2 : ec20782_2128_1_246 J x22121 x221222) → ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_328 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (@And.intro True (And (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222))) True.intro (@And.intro (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (@And.left (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (ec20782_2128_1_274 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)) (@And.intro (@Eq J x2122 x22121) (@Eq J x221222 x2222) (@And.left (@Eq J x2122 x22121) (@Eq J x221222 x2222) (ec20782_2128_1_276 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)) (@And.right (@Eq J x2122 x22121) (@Eq J x221222 x2222) (ec20782_2128_1_276 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h))))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (ec20782_2128_1_326 J x22121 x221221 x221222 (@And.left (ec20782_2128_1_246 J x22121 x221221) (ec20782_2128_1_246 J x22121 x221222) h_1) h_2))) Unit.unit))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) (h_1 : And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) ↦ ec20782_2128_1_432 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h (@And.left (ec20782_2128_1_246 J x22121 x221221) (ec20782_2128_1_246 J x22121 x221222) h_1)

@[reducible] noncomputable def ec20782_2128_1_434 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) → (x122 : J) → (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) → (x2122 : J) → (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) → (x22121 x221221 x221222 : J) → (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) → (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) → (h_1 : And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) → ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_328 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_338 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (@And.intro True (And (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222))) True.intro (@And.intro (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (@And.left (@Eq J x122 x221221) (And (@Eq J x2122 x22121) (@Eq J x221222 x2222)) (ec20782_2128_1_274 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)) (@And.intro (@Eq J x2122 x22121) (@Eq J x221222 x2222) (@And.left (@Eq J x2122 x22121) (@Eq J x221222 x2222) (ec20782_2128_1_276 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h)) (@And.right (@Eq J x2122 x22121) (@Eq J x221222 x2222) (ec20782_2128_1_276 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h))))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_337 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) Unit.unit (ec20782_2128_1_326 J x22121 x221221 x221222 (@And.left (ec20782_2128_1_246 J x22121 x221221) (ec20782_2128_1_246 J x22121 x221222) h_1) (@And.right (ec20782_2128_1_246 J x22121 x221221) (ec20782_2128_1_246 J x22121 x221222) h_1)))) Unit.unit))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x122 : J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (h : And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) (h_1 : And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222))))))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x2211 (ec20782_2128_1_35 J x22121 (ec20782_2128_1_2 J x221221 x221222))) (ec20782_2128_1_68 X J ec_h1 x2221 x2222)))))))))))) ↦ ec20782_2128_1_433 X J ec_h1 x11 x122 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 h h_1 (@And.right (ec20782_2128_1_246 J x22121 x221221) (ec20782_2128_1_246 J x22121 x221222) h_1)

@[reducible] noncomputable def ec20782_2128_1_435 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ w.1.2.2.1

@[reducible] noncomputable def ec20782_2128_1_436 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ w.1.2.2.2

@[reducible] noncomputable def ec20782_2128_1_437 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ (ec20782_2128_1_435 X J ec_h1 w).2

@[reducible] noncomputable def ec20782_2128_1_438 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ (ec20782_2128_1_437 X J ec_h1 w).2

@[reducible] noncomputable def ec20782_2128_1_439 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) → ec20782_2128_1_314 X J ec_h1 (ec20782_2128_1_310 X J ec_h1 (ec20782_2128_1_328 X J ec_h1 w.1.1.1 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.1.1.2.2) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 w.1.1.1 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.1.1.2.2))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 w.1.1.1 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.1.1.2.2))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_338 X J ec_h1 w.1.1.1 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.1.1.2.2)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_338 X J ec_h1 w.1.1.1 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.1.1.2.2) Unit.unit (@And.intro True (And (@Eq J w.1.1.2.2 (ec20782_2128_1_438 X J ec_h1 w).1) (And (@Eq J w.1.2.1.2.2 (ec20782_2128_1_437 X J ec_h1 w).1) (@Eq J (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).2))) True.intro (@And.intro (@Eq J w.1.1.2.2 (ec20782_2128_1_438 X J ec_h1 w).1) (And (@Eq J w.1.2.1.2.2 (ec20782_2128_1_437 X J ec_h1 w).1) (@Eq J (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).2)) (@And.left (@Eq J w.1.1.2.2 (ec20782_2128_1_438 X J ec_h1 w).1) (And (@Eq J w.1.2.1.2.2 (ec20782_2128_1_437 X J ec_h1 w).1) (@Eq J (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).2)) (ec20782_2128_1_274 X J ec_h1 w.1.1.1 w.1.1.2.2 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.2.1.2.2)) (@And.intro (@Eq J w.1.2.1.2.2 (ec20782_2128_1_437 X J ec_h1 w).1) (@Eq J (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).2) (@And.left (@Eq J w.1.2.1.2.2 (ec20782_2128_1_437 X J ec_h1 w).1) (@Eq J (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).2) (ec20782_2128_1_276 X J ec_h1 w.1.1.1 w.1.1.2.2 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.2.1.2.2)) (@And.right (@Eq J w.1.2.1.2.2 (ec20782_2128_1_437 X J ec_h1 w).1) (@Eq J (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).2) (ec20782_2128_1_276 X J ec_h1 w.1.1.1 w.1.1.2.2 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.2.1.2.2))))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 w.1.1.1 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.1.1.2.2))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_337 X J ec_h1 w.1.1.1 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.1.1.2.2)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_337 X J ec_h1 w.1.1.1 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.1.1.2.2) Unit.unit (ec20782_2128_1_326 J (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (@And.left (ec20782_2128_1_246 J (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1) (ec20782_2128_1_246 J (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2) w.2.2.1.2.2) (@And.right (ec20782_2128_1_246 J (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1) (ec20782_2128_1_246 J (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2) w.2.2.1.2.2)))) Unit.unit))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ ec20782_2128_1_434 X J ec_h1 w.1.1.1 w.1.1.2.2 w.1.2.1.1 w.1.2.1.2.2 (ec20782_2128_1_435 X J ec_h1 w).1 (ec20782_2128_1_437 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).1 (ec20782_2128_1_438 X J ec_h1 w).2 (ec20782_2128_1_436 X J ec_h1 w).1 (ec20782_2128_1_436 X J ec_h1 w).2 w.2.1.2.2 w.2.2.1.2.2

@[reducible] noncomputable def ec20782_2128_1_443 :
    (P : Type) → CommSemiring P → P → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_67 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_444 :
    (P : Type) → CommSemiring P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_71 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_448 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) ↦ ec20782_2128_1_28 P X Z (F c) x1 (ec20782_2128_1_61 Z x)

@[reducible] noncomputable def ec20782_2128_1_449 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) ↦ ec20782_2128_1_32 P X Z (F c) x221 (ec20782_2128_1_80 Z x)

@[reducible] noncomputable def ec20782_2128_1_450 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_25 P X Z (F c) x222 (ec20782_2128_1_78 Z x)

@[reducible] noncomputable def ec20782_2128_1_451 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) ↦ ec20782_2128_1_26 P X Z (F c) x21 (ec20782_2128_1_74 Z x)

@[reducible] noncomputable def ec20782_2128_1_452 :
    (P : Type) → (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P :=
  fun (P : Type) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ f (ec20782_2128_1_56 X x1 (ec20782_2128_1_52 X x21 (ec20782_2128_1_42 X x221 x222)))

@[reducible] noncomputable def ec20782_2128_1_454 :
    (P : Type) → CommSemiring P → (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_443 P ec_h0 (ec20782_2128_1_452 P X f x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_455 :
    (P : Type) → CommSemiring P → (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_454 P ec_h0 X f x1 x21 x221 x222 (ec20782_2128_1_444 P ec_h0)

@[reducible] noncomputable def ec20782_2128_1_456 :
    (P : Type) → CommSemiring P → (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_443 P ec_h0 (ec20782_2128_1_455 P ec_h0 X f x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_457 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_443 P ec_h0 (ec20782_2128_1_449 P X Z J F x c x221) (ec20782_2128_1_450 P X Z J F x c x222)

@[reducible] noncomputable def ec20782_2128_1_458 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) ↦ ec20782_2128_1_443 P ec_h0 (ec20782_2128_1_448 P X Z J F x c x1) (ec20782_2128_1_451 P X Z J F x c x21)

@[reducible] noncomputable def ec20782_2128_1_459 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) ↦ ec20782_2128_1_443 P ec_h0 (ec20782_2128_1_451 P X Z J F x c x21) (ec20782_2128_1_449 P X Z J F x c x221)

@[reducible] noncomputable def ec20782_2128_1_460 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_454 P ec_h0 X f x1 x21 x221 x222 (ec20782_2128_1_448 P X Z J F x c x1)

@[reducible] noncomputable def ec20782_2128_1_462 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_456 P ec_h0 X f x1 x21 x221 x222 (ec20782_2128_1_448 P X Z J F x c x1)

@[reducible] noncomputable def ec20782_2128_1_463 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_443 P ec_h0 (ec20782_2128_1_459 P ec_h0 X Z J F x c x21 x221) (ec20782_2128_1_450 P X Z J F x c x222)

@[reducible] noncomputable def ec20782_2128_1_464 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) ↦ ec20782_2128_1_443 P ec_h0 (ec20782_2128_1_458 P ec_h0 X Z J F x c x1 x21) (ec20782_2128_1_449 P X Z J F x c x221)

@[reducible] noncomputable def ec20782_2128_1_465 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_443 P ec_h0 (ec20782_2128_1_464 P ec_h0 X Z J F x c x1 x21 x221) (ec20782_2128_1_450 P X Z J F x c x222)

/-! ## Resources -/

abbrev regAB (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] :=
  Env p Y × t.Head p × t.D

abbrev regBC (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] :=
  Env p Y × t.Deck p

section
variable (t p Y)

abbrev regMesh := meshTensor t.D (regWB t L) (regAB t p Y) (regBC t p Y)

abbrev regular := tmul (regMesh t p Y) (broadcast (Rep L))

-- K₁.Idx Fintype does not need DecidableEq Y.
abbrev thinMesh (D : Type) [Fintype D] :=
  meshTensor t.Track (t.Rest L) D (Aft t p Y)

abbrev thin (D : Type) [Fintype D] := tmul (thinMesh t p Y D) (broadcast (Rep L))

end

/-- Both passive resource estimates needed by the bridge. -/
structure Allowance (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y]
    [NeZero (M p)] (s : ℕ) : Prop where
  reg : Passive L (regular t p Y) p.light (regularCost p Y (t.bundle p))
  thin {D : Type} [Fintype D]
    (h : (Fintype.card D : ℝ) ≤
      Real.exp (-100 * (R L : ℝ)) * Fintype.card (t.GateIdx p Y)) :
    Passive L (thin t p Y D) p.light (thinCost p s Y (t.bundle p))

/-! ## Expand one term of the script -/

namespace Script
variable (S : Script t p Y s (Poly L)) (j : Rep L)

section
variable (load : t.Pos → Matrix (K₀ p Y) (K₀ p Y) (Poly L))
  (mid : Call t p Y s → Matrix (Aft t p Y) (Fore t p Y) (Poly L))

variable [NeZero (M p)]

@[reducible] noncomputable def ec20782_4384_1_0 :
    (L : Nat) → OAI.NumberTheory.Transcendence.CurvePeriods.Pace L → Nat :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p

@[reducible] noncomputable def ec20782_4384_1_2 :
    (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → {β : Type} → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → β → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) β :=
  fun (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) ↦ @Prod.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t)

@[reducible] noncomputable def ec20782_4384_1_12 :
    (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → Prop :=
  fun (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t)

@[reducible] noncomputable def ec20782_4384_1_13 :
    (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (a : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (motive : (b : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) b a → Type) → motive a (@rfl (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) a) → (b : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (e : @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) b a) → motive b e :=
  fun (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) ↦ OAI.NumberTheory.Transcendence.Shared.Einstein.recLeft (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t)

@[reducible] noncomputable def ec20782_4384_1_14 :
    (L : Nat) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (a : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (motive : (b : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) b a → Type) → motive a (@rfl (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) a) → (b : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (e : @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) b a) → motive b e :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ OAI.NumberTheory.Transcendence.Shared.Einstein.recLeft (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)

@[reducible] noncomputable def ec20782_4384_1_15 :
    (L : Nat) → OAI.NumberTheory.Transcendence.CurvePeriods.Pace L → (Y : Type) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.StageClock L Y :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) ↦ @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.aMask L p Y

@[reducible] noncomputable def ec20782_4384_1_16 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → Prop :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)

@[reducible] noncomputable def ec20782_4384_1_18 :
    (L : Nat) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → Prop :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)

@[reducible] noncomputable def ec20782_4384_1_20 :
    (L : Nat) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → Type :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) ↦ OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t

@[reducible] noncomputable def ec20782_4384_1_22 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → Prop :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)

@[reducible] noncomputable def ec20782_4384_1_23 :
    (L : Nat) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → Prop :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) ↦ @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y)

@[reducible] noncomputable def ec20782_4384_1_25 :
    (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) :=
  fun (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) ↦ @ec20782_4384_1_2 t (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)

@[reducible] noncomputable def ec20782_4384_1_27 :
    (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t :=
  fun (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) ↦ @Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t)

@[reducible] noncomputable def ec20782_4384_1_28 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → {β : Type} → Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) β → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p)

@[reducible] noncomputable def ec20782_4384_1_29 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p → Prop :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p)

@[reducible] noncomputable def ec20782_4384_1_30 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → {β : Type} → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p → β → Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) β :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @Prod.mk (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p)

@[reducible] noncomputable def ec20782_4384_1_31 :
    (L : Nat) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → {β : Type} → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → β → Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) β :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) ↦ @Prod.mk (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y)

@[reducible] noncomputable def ec20782_4384_1_32 :
    (L : Nat) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → {β : Type} → Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) β → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) ↦ @Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y)

end

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

end Script
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Tracking
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Script arithmetic budgets and precision

Tracking ideal behavior at arbitrary places through arithmetic plays.
We combine height and precision budgets. If each knob is tracked,
then so is the whole play; we only need this once for each witness
view.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

variable {L : ℕ} {p : Pace L} {σ : qbar →+* ℂ}

def digits (p : Pace L) : ℝ := (m L : ℝ) ^ 30 * p.N

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Results
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry assembly interface

Assembly interface for results needed upstream in the proof of the
curve-period subspace theorem (e.g. for the reduction to hyperplanes).
Along with this go the local and height APIs (direct imports).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Module
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type}


/-! ## Exterior powers -/

section
variable {L : Type} [Field L]

variable [Fintype d]

lemma compound_basisMat_li (k : ℕ) (b : Basis d L (d → L)) :
    LinearIndependent L ((basisMat b).compound k).col := by
  classical
  exact Matrix.linearIndependent_cols_iff_isUnit.mpr
    (Matrix.compound_isUnit k (basisMat_unit b))

def compoundBasis (k : ℕ) (b : Basis d L (d → L)) :
    Basis (Set.powersetCard d k) L (Set.powersetCard d k → L) :=
  Basis.mk (compound_basisMat_li k b)
    ((compound_basisMat_li k b).span_eq_top_of_card_eq_finrank'
      (finrank_fintype_fun_eq_card L).symm).ge

end

namespace BasisSystem
variable [Fintype d]

def compound (B : BasisSystem S d) (k : ℕ) : BasisSystem S (Set.powersetCard d k) where
  matrix v := (B.matrix v).compound k
  wt v I := ∑ i ∈ I.val, B.wt v i
  li v := by
    classical
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr
      (Matrix.compound_isUnit k (B.unit v))

/-- Height estimates for compound coordinates with respect to a
minimizing basis. The constant C can be chosen independent of the time
parameter and basis. -/
structure WedgeBounds (B : BasisSystem S d) (k : ℕ) (C : ℝ) (t : ℝ)
    (e : d ≃ Fin (Fintype.card d)) (b : Basis d K (d → K)) : Prop where
  upper (I : Set.powersetCard d k) :
    (B.compound k).toTest.ht t (compoundBasis k b I) ≤
      (∑ i ∈ I.val, B.toTest.minimum t (e i).val) + C
  lower (I : Set.powersetCard d k) (x) (hx : (compoundBasis k b).repr x I ≠ 0) :
    (∑ i ∈ I.val, B.toTest.minimum t (e i).val) - C ≤
       (B.compound k).toTest.ht t x

end BasisSystem

/-! ## Assembly interface -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Height
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Heights for systems of tests

Line costs as heights for adelic gauges; comparisons and functoriality.
Includes naturality of the stable hull.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

namespace Marks
variable (S)

@[simp] lemma fill_val (f : S → ℝ) (v : S) : S.fill f v.val = f v :=
  dite_eq_left v.property

end Marks

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Joint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From products to bounds for generic points

Equivalence of the joint subspace property and the generic bounds.
Also a semistable failure witness for use upstream.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

variable [Fintype d] [Fintype e] {E : LocalCoeff S}

namespace BasisSystem
variable (B : BasisSystem S d)

/-- The normalized local penalty (-log of the factor)
for each test. -/
def penalty (x : d → K) (j : S × d) : ℝ :=
  j.1.val.weight * (log (supNormAt j.1.val x) -
    log ‖(B.toTest.test j.1).row j.2 x‖)

def total (x : d → K) : ℝ := ∑ j, B.penalty x j

def Regular (x : d → K) : Prop :=
  x ≠ 0 ∧ ∀ v (i : d), (B.toTest.test v).row i x ≠ 0

/-! ## Joint implies generic -/

/-! ## Generic implies joint -/

end BasisSystem

/-! ## Transfer and descent -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Wedge
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exterior coordinates for moving minima

For a square system the compound measures exterior coordinates.
Using only the determinant triangle bound, the sum of minima, and
an exchange of one basis vector, we get height estimates in both
directions for exterior coordinates in a minimum basis, to bounded error.

This lets us prove convergence from generic bounds: first for the
first minimum, then by exterior powers for all minima.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge
open Set (powersetCard)

variable [Fintype d]

namespace BasisSystem
variable (B : BasisSystem S d)

def evalMat (v : S) (b : Basis d K (d → K)) : Matrix d d v.val.Completion :=
  B.matrix v * (basisMat b).map (algebraMap K _)


end BasisSystem

open Finset (univ)

/-! ## From generic bounds to convergence -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Projective_Descent
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent for the subspace theorem

* Transport projective product results along field extensions.
* It suffices to work with the joint subspace property over arbitrarily
  large Galois number fields containing i, provided we can capture any given
  archimedean coefficient over large enough choices of field. We formulate
  this capture hypothesis as eventual membership in prescribed coefficient
  fields. See `descent`. Compare cor:extension of paper 6.
* Also record some details on models of algebraic closures of completions
  and compatibility with coefficients lying in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
namespace Descent

open Arith NumberField Filter
open scoped Classical

attribute [local instance] primes_fact

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} [Fintype d]

/-! ## Clarifications on the product statements -/

variable {P : IntermediateField ℚ ℂ} (hP : qbar ≤ P)

/-! ## Local lifts -/

/-! ## Global descent along a field extension -/

variable (j : F →+* K) (S : Marks F)

/-! ## Large Galois stages -/

abbrev Stage := FiniteGaloisIntermediateField ℚ qbar

scoped instance stage_NumberField (L : Stage) : NumberField L :=
  @NumberField.mk _ _ _ L.finiteDimensional

variable {D : Type} [Field D] [CharZero D] [IsAlgClosed D]

/-! ## Descent -/

/-- At large stages with a chosen i, prescribe local coefficient fields. -/
abbrev Staged := ∀ (L : Stage), RootI L → Coeff L

end Descent
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Projective_Proof
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subspace theorem for curve periods

Proof of thm:projective by assembling the following inputs.

* Curves supply comparison matrices generating the period field after
  sufficient base extension, equipped with associated arc data
  (`ArcPrimitivesGenerate`).
* Arc data yield loop gates (`ArcLeGate`).
* Swap/bridge/boost/etc., in the form `GateKeyFromArm`, give the key obstruction.
* Geometry and key reduction yield convergence for Betti systems - directly
  in the trivial case, with an algebraic proxy in the general case.
* Frame transfer gives the joint subspace property from this convergence.

We first apply these last two steps just in the trivial case, giving the
algebraic proxy via the polygon theorem. We then apply them unrestricted.
Finally we descend from large number fields using the coefficient coverage.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Descent NumberField

namespace ArmClass

variable (P : ArmClass) {K : Type} [Field K] [NumberField K] (i : RootI K)

def staged : Staged := fun _ i => (P.family i).field i

end ArmClass

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Topos_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites presented by points; concrete model of sheaves

For Godement cohomology and its applications throughout OAI.NumberTheory.Transcendence, we use
sites with a specified jointly conservative family of points. The coverage then
needs no separate field: an object is covered iff all its point fibers are.

A sheaf is represented by sets at those points, with a notion of which families
on site objects ("charts") are sections. Besides being quite convenient for
manual proofs about stalks, this model lets us make inverse images, maps of
sites over points, Godement resolutions, etc. **strictly** functorial. This
is useful for computing cohomology on diagrams with minimal casting.

This file gives baseline data structures. Interop with standard mathlib site
notions is provided separately.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v

variable {S : Site}

abbrev Sh.Hom (A : Sh S) (B : Sh S) := A.sheets.Hom B.sheets

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Topos_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Core API. Generation from a basis; chart and constant sheaves;
sections are maps from chart sheaves; abelian group structure. -/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : S.Obj}

namespace Sheets

/-- Maps injective on stalks reflect goodness. -/
lemma Map.reflect {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hinj : ∀ p, Function.Injective (f p)) {s : S.Fam A U}
    (h : b.Good (fun p x => f p (s p x))) : a.Good s := by
  apply a.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := a.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, e'⟩ := b.local_eq (hf ht) (h.res i) y (congrArg (f p) e)
  refine ⟨W, z, j ≫ i, S.map_comp .., (ht.res j).congr fun q z' => hinj q ?_⟩
  simpa using e' q z'

lemma eq_of_le {a a' : Sheets A} (h : a.Map a' (fun _ x => x)) : a = a' :=
  ext fun _ _ => ⟨fun hs => h hs, fun hs => h.reflect (fun _ => Function.injective_id) hs⟩

end Sheets

def Site.yon (S : Site) (U : S.Obj) : Sh S := ⟨_, S.chart U⟩

def Site.yonMap (S : Site) {U V : S.Obj} (i : U ⟶ V) : (S.yon U).Hom (S.yon V) :=
  ⟨_, (S.chart_good i).map⟩

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Topos_Geom
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse image along a geometric map

A map is specified by points-to-points and by the inverse image on charts
(over those points). To pull a sheaf back, compose on stalks; as generators,
use all composites with sections of the inverse images of charts.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}

lemma pull_chart (U : T.Obj) : f.pullSheets (T.chart U) = f.over U :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hu => f.pull_good hu (T.chart_good_id U)

lemma pull_comp (g : Geom R S) (a : Sheets A) :
    (f.comp g).pullSheets a = g.pullSheets (f.pullSheets a) :=
  Sheets.eq_of_le <| (f.comp g).from_pull fun _ s => g.pull_map (f.pullSec s).map

lemma pull_id (a : Sheets A) : (id T).pullSheets a = a :=
  Sheets.eq_of_le <| (id T).from_pull fun _ s => s.map

end Geom

lemma Sheets.Map.pull_trans
    {R : Site} {S : Site} {T : Site}
    {g : Geom S T} {f : Geom R S}
    {A : T.pt → Type*} {a : Sheets A} {B : S.pt → Type*} {b : Sheets B}
    {C : R.pt → Type*} {c : Sheets C}
    {u : ∀ p, A (g p) → B p} {v : ∀ p, B (f p) → C p}
    (hu : (g.pullSheets a).Map b u) (hv : (f.pullSheets b).Map c v) :
    ((g.comp f).pullSheets a).Map c (fun p x => v p (u _ x)) := by
  rw [Geom.pull_comp]
  exact hv.comp (f.pull_map hu)

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_Comonad_Finite
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite products and predicates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
open CategoryTheory

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}

/-- A predicate on the stalks defines a subsheaf. -/
def Open (a : Sheets A) (P : ∀ p, A p → Prop) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s : S.Fam A U⦄, a.Good s → ∀ ⦃p : S.pt⦄ (x : S.ptOver U p),
    P p (s p x) → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z))

end OAI.NumberTheory.Transcendence.Sheets
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_ModSh_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

structure RingSh (S : Site.{u}) where
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)

attribute [instance] RingSh.instCommRing

instance instCoeFunRingShForallPtType {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩

structure ModSh {S : Site.{u}} (R : RingSh.{u,v} S) where
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)

attribute [instance] ModSh.instAddCommGroup ModSh.instModule

instance instCoeFunModShForallPtType {S : Site.{u}} {R : RingSh.{u,v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩

namespace RingSh

variable (R : RingSh S)

abbrev Raw := ∀ p, R p

instance instAdditiveStalkSheets : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg

end RingSh

variable {R : RingSh S}

namespace ModSh

variable (M : ModSh R)

abbrev Raw := ∀ p, M p

instance instAdditiveStalkSheets : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg

end ModSh

/-- Morphism of sheaves of rings on the same site. -/
@[ext] structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

/-- Morphism of modules over the same sheaf of rings. -/
@[ext] structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

namespace RingSh.Hom

variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}

instance instCoeFunForallRingHomStalk : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩

def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by ext; rfl

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end RingSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}

instance instCoeFunForallLinearMapStalkIdStalk : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩

def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by ext; rfl

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end ModSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R}

def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) where
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h)

instance instZero : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩

instance instAdd : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩

instance instNeg : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩

instance instSub : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩

@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl

end ModSh.Hom

@[ext] structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

@[ext] structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

@[ext] structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)

instance instCoeFunEquivForallRingEquivStalk {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩

instance instCoeFunEquivForallLinearEquivStalkIdStalk {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_ModSh_Sections
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rings and modules of sections

`A.Sec U` denotes sections over a chart, `A.Sections` global sections,
`A.Over a` sections over an arbitrary sheaf of sets (= spread).
Sections can be evaluated like a function: `s p x`, where `x` is the lift of
the point `p`; for global sections use `s p ()`.

Implementation note: define bundled sheaves with `def` (preferably
`@[implicit_reducible]`), not `abbrev` which could break typeclass synthesis
for e.g. `A.sheets.Additive`. This applies also to `AbSh`.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

variable {D : S.pt → Type*} {d : Sheets D}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}

class HasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) : Prop where
  one : a.Global 1
  mul : a.Map₂ a a (fun _ ↦ (· * ·))

class HasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B) : Prop where
  smul : a.Map₂ b b (fun _ ↦ (· • ·))

variable {a : Sheets A} {b : Sheets B} {U : S.Obj}

section

variable [∀ p, SMul (A p) (B p)] [hs : a.HasSMul b]

instance instSMulHom : SMul (d.Hom a) (d.Hom b) :=
  ⟨fun f g ↦ ⟨f.app • g.app, fun _ _ h ↦ hs.smul (f.map h) (g.map h)⟩⟩

@[simp] lemma Hom.smul_app (f : d.Hom a) (g : d.Hom b) :
    (f • g).app = f.app • g.app := rfl

end

section

variable [∀ p, One (A p)] [∀ p, Mul (A p)]

lemma global_one (a : Sheets A) [hm : a.HasMul] : a.Global 1 := hm.one

lemma good_one (a : Sheets A) [a.HasMul] (U : S.Obj) : a.Good (U := U) 1 :=
  a.global_one U

variable [hm : a.HasMul]

lemma Good.mul {s t : S.Fam A U} (h : a.Good s) (h' : a.Good t) : a.Good (s * t) :=
  hm.mul h h'

instance instOneHom : One (d.Hom a) := ⟨⟨1, fun _ _ _ ↦ a.good_one _⟩⟩

instance instMulHom : Mul (d.Hom a) :=
  ⟨fun f g ↦ ⟨f.app * g.app, fun _ _ h ↦ (f.map h).mul (g.map h)⟩⟩

@[simp] lemma Hom.one_app : (1 : d.Hom a).app = 1 := rfl

@[simp] lemma Hom.mul_app (f g : d.Hom a) : (f * g).app = f.app * g.app := rfl

end

section

variable [∀ p, CommRing (A p)]

lemma Good.pow [a.HasMul] {s : S.Fam A U} (h : a.Good s) (n : ℕ) : a.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact a.good_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

instance instPowHomNatOfHasMul [a.HasMul] : Pow (d.Hom a) ℕ :=
  ⟨fun f n ↦ ⟨f.app ^ n, fun _ _ h ↦ (f.map h).pow n⟩⟩

lemma good_natCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℕ) :
    a.Good (U := U) n := by
  simpa only [nsmul_eq_mul, mul_one] using (a.good_one U).nsmul n

lemma good_intCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℤ) :
    a.Good (U := U) n := by
  simpa only [zsmul_eq_mul, mul_one] using (a.good_one U).zsmul n

@[simp] lemma Hom.pow_app [a.HasMul] (f : d.Hom a) (n : ℕ) : (f^n).app = f.app ^ n := rfl

variable [a.Additive] [a.HasMul]

instance instNatCastHom : NatCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_natCast _ n⟩⟩
instance instIntCastHom : IntCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_intCast _ n⟩⟩

instance instCommRingHom : CommRing (d.Hom a) := by
  apply Function.Injective.commRing Hom.app Hom.app_injective <;> intros <;> rfl

@[simp] lemma Hom.natCast_app (n : ℕ) : (n : d.Hom a).app = n := rfl
@[simp] lemma Hom.intCast_app (n : ℤ) : (n : d.Hom a).app = n := rfl

variable [∀ p, AddCommGroup (B p)] [∀ p, Module (A p) (B p)] [b.Additive] [a.HasSMul b]

instance instModuleHom : Module (d.Hom a) (d.Hom b) where
  one_smul f := Hom.ext (one_smul (∀ p, D p → A p) f.app)
  mul_smul f g h := Hom.ext (mul_smul f.app g.app h.app)
  smul_zero f := Hom.ext (smul_zero f.app)
  smul_add f g h := Hom.ext (smul_add f.app g.app h.app)
  add_smul f g h := Hom.ext (add_smul f.app g.app h.app)
  zero_smul f := Hom.ext (zero_smul (∀ p, D p → A p) f.app)

end

end Sheets

variable {R : RingSh S}

instance instHasMulStalkSheets (R : RingSh S) : R.sheets.HasMul where
  one _ := R.good_one
  mul _ _ _ := R.good_mul

instance instHasSMulStalkStalkSheetsSheets (M : ModSh R) : R.sheets.HasSMul M.sheets where
  smul _ _ _ := M.good_smul

abbrev RingSh.Over (R : RingSh S) (d : Sheets D) := d.Hom R.sheets
abbrev RingSh.Sec (R : RingSh S) := R.sheets.Sec
abbrev RingSh.Sections (R : RingSh S) := R.sheets.Sections

abbrev ModSh.Over (M : ModSh R) (d : Sheets D) := d.Hom M.sheets
abbrev ModSh.Sec (M : ModSh R) := M.sheets.Sec
abbrev ModSh.Sections (M : ModSh R) := M.sheets.Sections

variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory

namespace RingSh

variable (R)

/-- Evaluation of sections. -/
def eval (d : Sheets D) (p : S.pt) (x : D p) : R.Over d →+* R p where
  toFun s := s p x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Precomposition of sections. -/
def pre (f : e.Hom d) : R.Over d →+* R.Over e where
  toFun s := s.comp f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def res (i : V ⟶ U) : R.Sec U →+* R.Sec V :=
  R.pre (S.yonMap i)

variable {R} {T : RingSh S}

def Hom.over (f : R.Hom T) (d : Sheets D) : R.Over d →+* T.Over d where
  toFun s := f.toSheets.comp s
  map_one' := by ext; exact map_one (f _)
  map_zero' := by ext; exact map_zero (f _)
  map_add' _ _ := by ext; exact map_add (f _) _ _
  map_mul' _ _ := by ext; exact map_mul (f _) _ _

def Hom.sec (f : R.Hom T) (U : S.Obj) : R.Sec U →+* T.Sec U := f.over _

def Hom.sections (f : R.Hom T) : R.Sections →+* T.Sections := f.over _

end RingSh

namespace ModSh

variable (M : ModSh R)

def eval (d : Sheets D) (p : S.pt) (x : D p) :
    M.Over d →ₛₗ[R.eval d p x] M p where
  toFun s := s p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pre (f : e.Hom d) : M.Over d →ₛₗ[R.pre f] M.Over e where
  toFun s := s.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def res (i : V ⟶ U) : M.Sec U →ₛₗ[R.res i] M.Sec V :=
  M.pre (S.yonMap i)

variable {M} {N : ModSh R}

def Hom.over (f : M.Hom N) (d : Sheets D) : M.Over d →ₗ[R.Over d] N.Over d where
  toFun s := f.toSheets.comp s
  map_add' _ _ := by ext; exact map_add (f _) _ _
  map_smul' _ _ := by ext; exact map_smul (f _) _ _

def Hom.sec (f : M.Hom N) (U : S.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U :=
  f.over _

def Hom.sections (f : M.Hom N) : M.Sections →ₗ[R.Sections] N.Sections :=
  f.over _

end ModSh

namespace RingSh
variable (M : RingSh S)

@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl

@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl

@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl

variable {M} {N : RingSh S}

@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl

@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl

end RingSh

namespace ModSh
variable (M : ModSh R)

@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl

@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl

@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl

variable {M} {N : ModSh R}

@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl

@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl

end ModSh

namespace RingSh.Equiv

variable {M : RingSh S} {N : RingSh S} {P : RingSh S}

def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toRingHom
  good := f.good

@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toRingHom := rfl

def refl (M : RingSh S) : M.Equiv M where
  stalk _ := RingEquiv.refl _
  good _ _ h := h

@[simp] lemma refl_stalk (p : S.pt) : refl M p = RingEquiv.refl _ := rfl

def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)

@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl

def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)

@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl

@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl

def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃+* N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)

@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl

end RingSh.Equiv

namespace ModSh.Equiv

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toLinearMap
  good := f.good

@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toLinearMap := rfl

def refl (M : ModSh R) : M.Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good _ _ h := h

@[simp] lemma refl_stalk (p : S.pt) : refl M p = LinearEquiv.refl _ _ := rfl

def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)

@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl

def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)

@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl

@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl

def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃ₗ[R.Over d] N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)

@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl

end ModSh.Equiv

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_ModSh_Map
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps of modules over ringed sites

We consider maps of modules not just on the same ringed site, but relative to
an arbitrary geometric map and compatible ring map (`RingSh.Map`). Equivalently
they are maps from the pullback module. Many arguments with pullback modules are
simpler using relative maps plus the stalkwise base change predicate
(`ModSh.Map.IsBC`, in a subsequent file).

Under composition, raw maps `M.Raw → N.Raw` simply compose. This makes it
easy to relate different composites with propositionally equal base maps,
or work with prescribed base maps with the help of `ModSh.Map.compAs`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {Z : Site}

variable {f : Geom X Y} {g : Geom Y Z}

/-- Ring map relative to a geometric map. -/
@[ext]
structure RingSh.Map (f : Geom X Y) (S : RingSh Y) (R : RingSh X) where
  stalk (p : X.pt) : S (f p) →+* R p
  good : (f.pullSheets S.sheets).Map R.sheets (fun p ↦ stalk p)

variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

/-- Module map relative to a morphism of ringed sites. -/
@[ext]
structure ModSh.Map (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) where
  stalk (p : X.pt) : N (f p) →ₛₗ[φ.stalk p] M p
  good : (f.pullSheets N.sheets).Map M.sheets (fun p ↦ stalk p)

namespace RingSh.Map

instance instCoeFunForallRingHomStalkPt : CoeFun (Map f S R) (fun _ ↦ ∀ p, S (f p) →+* R p) := ⟨stalk⟩

variable (φ : Map f S R)

def rawMap : S.Raw →+* R.Raw where
  toFun s p := φ p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (φ p) _ _
  map_mul' _ _ := funext fun p ↦ map_mul (φ p) _ _
  map_zero' := funext fun p ↦ map_zero (φ p)
  map_one' := funext fun p ↦ map_one (φ p)

def comp (ψ : Map g T S) : Map (g.comp f) T R where
  stalk p := (φ p).comp (ψ (f p))
  good := ψ.good.pull_trans φ.good

@[simp] lemma comp_rawMap_apply (ψ : Map g T S) (s : T.Raw) :
    (φ.comp ψ).rawMap s = φ.rawMap (ψ.rawMap s) := rfl

def ofId {T : RingSh X} (h : T.Hom R) : Map (Geom.id X) T R where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good

def id (R : RingSh X) : Map (Geom.id X) R R := ofId (Hom.id R)

@[simp] lemma id_rawMap : (id R).rawMap = RingHom.id R.Raw := rfl

end RingSh.Map

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

instance instCoeFunForallLinearMapStalkPtStalkStalk : CoeFun (Map φ N M) (fun _ ↦ ∀ p, N (f p) →ₛₗ[φ p] M p) := ⟨stalk⟩

variable (u : Map φ N M)

def rawMap : N.Raw →ₛₗ[φ.rawMap] M.Raw where
  toFun s p := u p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (u p) _ _
  map_smul' _ _ := funext fun p ↦ (u p).map_smulₛₗ _ _

def comp (v : Map ψ P N) : Map (φ.comp ψ) P M where
  stalk p := by
    letI : RingHomCompTriple (ψ (f p)) (φ p) ((φ p).comp (ψ (f p))) := ⟨rfl⟩
    exact (LinearMap.comp (σ₁₃ := (φ p).comp (ψ (f p))) (u p) (v (f p)) :
      P (g (f p)) →ₛₗ[(φ p).comp (ψ (f p))] M p)
  good := v.good.pull_trans u.good

@[simp] lemma comp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.comp v).rawMap s = u.rawMap (v.rawMap s) := rfl

def precomp {N' : ModSh S} (h : N'.Hom N) : Map φ N' M where
  stalk p := (u p).comp (h (f p))
  good := u.good.comp (f.pull_map h.good)

def postcomp {M' : ModSh R} (h : M.Hom M') : Map φ N M' where
  stalk p := (h p).comp (u p)
  good := h.good.comp u.good

@[simp] lemma precomp_stalk {N' : ModSh S} (h : N'.Hom N) (p : X.pt) :
    u.precomp h p = (u p).comp (h (f p)) := rfl
@[simp] lemma postcomp_stalk {M' : ModSh R} (h : M.Hom M') (p : X.pt) :
    u.postcomp h p = (h p).comp (u p) := rfl
@[simp] lemma precomp_rawMap_apply {N' : ModSh S} (h : N'.Hom N) (s : N'.Raw) :
    (u.precomp h).rawMap s = u.rawMap (h.rawMap s) := rfl
@[simp] lemma postcomp_rawMap_apply {M' : ModSh R} (h : M.Hom M') (s : N.Raw) :
    (u.postcomp h).rawMap s = h.rawMap (u.rawMap s) := rfl

variable {M' : ModSh R}

def ofId (h : M.Hom M') : Map (RingSh.Map.id R) M M' where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good

def id (M : ModSh R) : Map (RingSh.Map.id R) M M := ofId (Hom.id M)

@[simp] lemma id_rawMap_apply (s : M.Raw) : (id M).rawMap s = s := rfl

end ModSh.Map

section Sections

variable {D : X.pt → Type*} {E : Y.pt → Type*}
  {d : Sheets D} {e : Sheets E}

namespace RingSh.Map

variable (φ)

def «over» (h : d.Hom (f.pullSheets e)) : S.Over e →+* R.Over d where
  toFun s := {
    app p x := φ p (s (f p) (h p x))
    map := φ.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by ext; exact map_add (φ _) _ _
  map_mul' _ _ := by ext; exact map_mul (φ _) _ _
  map_one' := by ext; exact map_one (φ _)
  map_zero' := by ext; exact map_zero (φ _)

def sections : S.Sections →+* R.Sections :=
  φ.over {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }

@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : S.Over e) (p : X.pt) (x : D p) :
    φ.over h s p x = φ p (s (f p) (h p x)) := rfl

@[simp] lemma sections_apply (s : S.Sections) (p : X.pt) (x : Unit) :
    φ.sections s p x = φ p (s (f p) x) := rfl

end RingSh.Map

namespace ModSh.Map

variable (u : Map φ N M)

def «over» (h : d.Hom (f.pullSheets e)) :
    N.Over e →ₛₗ[φ.over h] M.Over d where
  toFun s := {
    app p x := u p (s (f p) (h p x))
    map := u.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by ext; exact map_add (u _) _ _
  map_smul' _ _ := by ext; exact LinearMap.map_smulₛₗ (u _) _ _

def sections : N.Sections →ₛₗ[φ.sections] M.Sections :=
  u.over (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }

@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : N.Over e) (p : X.pt) (x : D p) :
    u.over h s p x = u p (s (f p) (h p x)) := rfl

@[simp] lemma sections_apply (s : N.Sections) (p : X.pt) (x : Unit) :
    u.sections s p x = u p (s (f p) x) := rfl

end ModSh.Map

variable {U : X.Obj} {V : Y.Obj}

def RingSh.Map.sec (φ : RingSh.Map f S R) (h : (f.over V).Sec U) :
    S.Sec V →+* R.Sec U :=
  φ.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }

def ModSh.Map.sec (u : ModSh.Map φ N M) (h : (f.over V).Sec U) :
    N.Sec V →ₛₗ[φ.sec h] M.Sec U :=
  u.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }

@[simp] lemma RingSh.Map.sec_apply (φ : RingSh.Map f S R) (h : (f.over V).Sec U)
    (s : S.Sec V) (p : X.pt) (x : X.ptOver U p) :
    φ.sec h s p x = φ p (s (f p) (h p x)) := rfl

@[simp] lemma ModSh.Map.sec_apply (u : ModSh.Map φ N M) (h : (f.over V).Sec U)
    (s : N.Sec V) (p : X.pt) (x : X.ptOver U p) :
    u.sec h s p x = u p (s (f p) (h p x)) := rfl

end Sections

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_CDGASh_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaves of CDGAs

A `CDGASh` consists of a CDGA at each stalk with sheets so that
algebraic operations are sheaf morphisms and degree predicates
define subsheaves (`Sheets.Open`). In particular there is the
degree-zero sheaf of rings, and a sheaf of modules in each degree.

We use maps across sites:

* `Map f A B`: a map from `A` to `B`, over a fixed geometric map `f`
  (which goes backwards).
* `Hom A B`: over identity.
* `Arrow A B`: bundles the geometric map. Useful to express naturality
  even when geometric maps are only propositionally equal.
* `Map.comp` for composition. Use `Map.pre`/`Map.post` for composing
  with a vertical (`Hom`) map, keeping prior geometric base.
* `Arrow.ext`, or `Map.arrow_ext_raw` using products of stalks.

Implementation: as with `CDGA` and `ModSh`, recommend
`@[implicit_reducible] def` rather than `abbrev` for constructors
of `CDGASh`, so for example the `Sheets.Additive` instance synthesizes.
For computations with composite `app`s it may help to set
`attribute [local implicit_reducible] Geom.comp Geom.id`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

structure CDGASh (S : Site.{u}) where
  stalk : S.pt → CDGA.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive
  hasMul : sheets.HasMul
  open_deg (i : ℤ) : sheets.Open (fun p x => x ∈ (stalk p).deg i)
  map_sign : sheets.Map sheets (fun p => (stalk p).sign)
  map_d : sheets.Map sheets (fun p => (stalk p).d)

namespace CDGASh

attribute [instance] additive hasMul

/-! ## Maps and arrows -/

/-! ## Pullback and constant sheaf -/

end CDGASh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Topos_Diagram
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diagrams of sites, with coefficient systems

Package (J)-diagrams of sites, coefficient systems on them (`CxSh` on
each site, with arrows **backwards** along the site maps), and maps between
these. No cartesianness conditions.

* `Sites J`, arrows natural in (J) called `Map`.
* `Coeffs S` on fixed `S : Sites J`. Two kinds of arrows:
  * `Coeffs.Arrow A B` over an arbitrary geometric map **from B's
    diagram to A's diagram**, just consisting of `CxSh.Arrow`s
    satisfying naturality.
  * `Coeffs.Hom A B` when both live over `S`, for vertical arrows,
    i.e. those covering the identity.
* Composition `g.comp f` = first `f`, then `g`.
* All allow restriction along `I ⥤ J`, by `pre`.
* Constant coefficients.
-/

section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe u v

/-- A diagram of sites. -/
structure Sites (J : Type*) [Category* J] where
  obj : J → Site.{u}
  map {i j : J} (f : i ⟶ j) : Geom (obj i) (obj j)
  map_id (i) : map (𝟙 i) = .id _
  map_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = (map g).comp (map f)

variable {J I : Type*} [Category* J] [Category* I]

namespace Sites

attribute [simp] map_id

@[ext]
structure Map (S : Sites J) (T : Sites J) where
  app (i) : Geom (S.obj i) (T.obj i)
  naturality {i j} (f : i ⟶ j) :
    (T.map f).comp (app i) = (app j).comp (S.map f)

variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}

/-- Restriction of diagrams. -/
@[implicit_reducible]
def pre (S : Sites J) (F : I ⥤ J) : Sites I where
  obj i := S.obj (F.obj i)
  map f := S.map (F.map f)
  map_id _ := by rw [F.map_id, S.map_id]
  map_comp _ _ := by rw [F.map_comp, S.map_comp]

@[implicit_reducible]
def Map.pre (α : S.Map T) (F : I ⥤ J) : (S.pre F).Map (T.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

end Sites

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_CDGASh_Raw
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ847CP.Transcendence_Geo_Betti_Frame
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cochains represented on generators, and their chains

A frame `F` is a functor in coefficients `A ↦ F.cochain A` (a cochain
complex) together with an identification degreewise with all functions
from a set of generators `F.gen i` to `A`.

This allows constructing a chain complex for `F` automatically: terms are
`F.gen i →₀ A`; mapping this out to `B` represents cochains with
coefficients in `A →+ B`. So we transpose the differential simply using
Yoneda; there are no finiteness conditions to check. Similarly any natural
map of cochains induces a chain map in the other direction.

We provide both orientations of the degrees:
* Natural orientation, degree i chains are `F.gen i →₀ A`.
  Boundary operator `F.boundary (h : i + 1 = j)`.
* As `F.chain A : Cx`, degrees negated. `F.chainEq i (h : i + j = 0)`
  identifies the term in cohomological degree j with `F.gen i →₀ A`.

This file provides the additive adjunction with `A →+ B`. See elsewhere
for duality over fields.
-/

section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Betti

/-- A cochain complex functor in coefficients, represented degreewise. -/
structure Frame where
  cochain (A : Type) [AddCommGroup A] : Cx.{0}
  post {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    cochain A ⟶ₖ cochain B
  gen : ℤ → Type
  eval {A : Type} [AddCommGroup A] {i : ℤ} : (cochain A).E i ≃+ (gen i → A)
  eval_post {A B : Type} [AddCommGroup A] [AddCommGroup B] {i : ℤ} (f : A →+ B)
      (x : (cochain A).E i) (s : gen i) :
    eval ((post f).f i x) s = f (eval x s)

namespace Frame

attribute [simp] eval_post

/-! ## Category of frames -/

/-! ## Chains and the evaluation adjunction -/

/-! ## Boundary operator -/

/-! ## Pushforward on chains -/

/-! ## Chain complex, in cohomological indexing -/

/-! ## Evaluation pairing -/

/-! ## Positive indexing: cycles and their classes -/

/-! ## Evaluation descends to (co)homology -/

/-! ## Compatibility with coefficient maps -/

end Frame
end OAI.NumberTheory.Transcendence.Betti
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Simplicial_Shuffle
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shuffle signs

`sh h f` is a sum over signed paths in an `a` by `b` rectangle,
testing each path by applying `f` to its two coordinate maps in Δ.
It's defined by recursion (prepend a step) rather than choosing
a type for paths.

We prove the boundary formula in functional form. For positive
dimensions it is `sh_boundary`; at dimension zero the shuffle
simplifies to a single term (`sh_zero_left`, `sh_zero_right`).
We also prove symmetry and associativity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SC

open CategoryTheory SimplexCategory Simplicial Cx

variable {n a b c : ℕ}

namespace Sh

/-- Function underlying a map in Δ. -/
@[expose] def val (α : ⦋n⦌ ⟶ ⦋a⦌) : Fin (n+1) → Fin (a+1) :=
  α.toOrderHom

@[simp] lemma val_id (i : Fin (n+1)) : val (𝟙 _) i = i := rfl

@[simp] lemma val_comp (α : ⦋n⦌ ⟶ ⦋a⦌) (β : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (n+1)) :
    val (α ≫ β) i = val β (val α i) := rfl

@[simp] lemma val_δ (j : Fin (n+2)) (i : Fin (n+1)) :
    val (δ j) i = j.succAbove i := rfl

end Sh

open _root_.OAI.NumberTheory.Transcendence.SC.Sh

@[expose] def collapse (n : ℕ) : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0

@[simp]
lemma comp_collapse (α : ⦋n⦌ ⟶ ⦋a⦌) : α ≫ collapse a = collapse n :=
  Subsingleton.elim _ _

@[simp]
lemma Sh.val_collapse (i : Fin (n+1)) : val (collapse n) i = 0 :=
  by rfl

variable {G : Type*} [AddCommGroup G]

/-- Induction on a split `a+b=n`. -/
@[elab_as_elim]
lemma Sh.induction {P : ∀ a b n : ℕ, a+b=n → Prop}
    (left : ∀ b, P 0 b b (Nat.zero_add b))
    (right : ∀ a, P a 0 a rfl)
    (step : ∀ (a b n : ℕ) (h : (a+1)+(b+1)=n+1),
      P a (b+1) n (by omega) → P (a+1) b n (by omega) → P (a+1) (b+1) (n+1) h)
    (a b n : ℕ) (h : a+b=n) :
    P a b n h := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    apply left
  | succ n ih =>
    cases a with
    | zero => obtain rfl : b = n+1 := by omega
              apply left
    | succ a =>
      cases b with
      | zero => obtain rfl : a = n := by omega
                apply right
      | succ b => exact step a b n h (ih _ _ (by omega)) (ih _ _ (by omega))

section Cut

/-- Front `a`-face for a cut at `a`. -/
@[expose] def front (h : a+b=n) : ⦋a⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => h⟩

/-- Back `b`-face for a cut at `a`. -/
@[expose] def back (h : a+b=n) : ⦋b⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨a + i.val, by omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩

end Cut

end OAI.NumberTheory.Transcendence.SC
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Betti_Path
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path evaluation and first cohomology

`pathEval p c` evaluates a one-cochain at the singular simplex attached
to a path from its source to its target; `loopValue` pairs loops with
cohomology. We identify H¹ on path-connected spaces with additive
homomorphisms on the fundamental group via this pairing.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X}
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {R : Type} [Ring R]

open scoped unitInterval

lemma contractible_interval : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩

attribute [local instance] contractible_interval

/-! ### Loops -/

/-! ### Identification with fundamental group characters -/

end OAI.NumberTheory.Transcendence.Betti
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MixedTate_Cell_Map
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying functors to cells

* `ZArrow.mapZ`.
* `A.map F`, `Cell.mapMap F f`, `A.mapTrans τ`, `A.mapCompIso F G`.
* `mapSingleIso`, `mapConeIso`, `mapPairIso`, `mapShiftIso`.

Also API `Cell.Hom.Spot` asserting a matrix has given `ij`
entry, isolated in both row and column. This composes and is
preserved by many operations. Handy for coherence checks: reduce
to comparing entries by `ext`, then compute composite `Spot`s
and use `.compare`, `.post`, `.pre`. See e.g. `mapTrans_naturality`.

Tip: when composing spot facts, give the morphism and index
explicitly in the `*_spot` facts (so elaboration doesn't try
inferring a morphism from reduced entries). For coherence
related to map composition, consider
`attribute [local implicit_reducible] CategoryTheory.Functor.comp CategoryTheory.Functor.id`
`attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj`.
-/

section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence

universe v u v' u' v'' u''
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]


/-- Version of `Functor.comp_obj` for dsimp, to use with
`attribute [local implicit_reducible] CategoryTheory.Functor.comp`. -/
lemma Cell.functor_comp_obj (F : C ⥤ D) (G : D ⥤ E) (X : C) :
    (F ⋙ G).obj X = G.obj (F.obj X) := rfl
lemma Cell.functor_id_obj (X : C) : (𝟭 C).obj X = X := rfl
attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MixedTate_Cell_CohNat
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Naturality of cell cochains, and scalars

* `A.cohNat (α : NatX P Q)` the induced map `A.coh P ⟶ₖ A.coh Q`.
  `A.cohTrans` categorical spelling (same universe).
* `A.cohMapIso F Q : (A.map F).coh Q ≅ A.coh (F.op ⋙ Q)`.
* `A.cohAlong F (α : NatX P (F.op ⋙ Q))` the map
  `A.coh P ⟶ₖ (A.map F).coh Q`.
* Scalar action instance `[ScalarF R P] → (A.coh P).Scalar R`.
-/

section
noncomputable section
open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence

attribute [local simp] Cell.functor_comp_obj

universe v u v' u' v'' u'' w z t
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]
variable {P : Cᵒᵖ ⥤ Cx.{w}} {Q : Cᵒᵖ ⥤ Cx.{z}} {n : ℤ}

lemma Cell.functor_op_obj_op (F : C ⥤ D) (X : C) :
    F.op.obj (op X) = op (F.obj X) := rfl

attribute [local simp] Cell.functor_op_obj_op

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_BlockHull
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximate combinations, blockwise

Tracking approximate expansions on a state space when an extra register
is present. Blocks are operators on the state space.
-/

section

namespace OAI.NumberTheory.Transcendence

open Real (exp log)
open Matrix
open scoped Matrix.Norms.Operator Kronecker

variable {m n k X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def BlockHull (S : Set (Matrix X Y ℂ)) (h p : ℝ)
    (A : Matrix (m × X) (n × Y) ℂ) : Prop :=
  ∀ i j, HullApprox S h p (A.prodBlock i j)

end OAI.NumberTheory.Transcendence
end
end


